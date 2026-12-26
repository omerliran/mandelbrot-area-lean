module

public import KB.YoccozInterior
public import MandelbrotArea.Neutral
public import MandelbrotArea.FatouRecurrent
public import MandelbrotArea.Link
public import MandelbrotArea.Moments
public import MandelbrotArea.RadialSumTransfer

/-!
# Consequences of the exceptional-area decomposition

The neutral, nonrecurrent and interior branches are proved locally. Both inputs
to `assemble` below are the exact other checked statements. Keeping them
as premises separates the archive of independent checks from local proofs.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

theorem ScienceJournal.neutral_null :
    MeasureTheory.volume {c : ℂ | ScienceJournal.MandelbrotArea.Periods.Indifferent c} = 0 := by
  refine measure_mono_null ?_ MandelbrotArea.Periods.neutral_null
  rintro c ⟨q, z, hq, hp, hd⟩
  cases q with
  | zero => exact (Nat.lt_irrefl _ hq).elim
  | succ n =>
    obtain ⟨e,d⟩ := MandelbrotArea.Periods.state c z (n+1)
    exact mem_iUnion.mpr ⟨n,z,e.trans hp,(congrArg norm d.deriv.symm).trans hd⟩

theorem ScienceJournal.nonrecurrent_null :
    MeasureTheory.volume {c : ℂ | c ∈ ScienceJournal.MandelbrotArea.Periods.exceptional ∧
  ScienceJournal.MandelbrotArea.Periods.NoRenormalization c ∧ ¬ ScienceJournal.MandelbrotArea.Periods.Indifferent c ∧
  ¬ ScienceJournal.MandelbrotArea.Periods.CriticalRecurrent c} = 0 := by
  have h := MeasureTheory.ae_iff.mp (eventuallyEqSet_iff.mp
    MandelbrotArea.Periods.Renorm.Recurrence.Fatou.ae_recurrence)
  refine measure_mono_null ?_ h
  rintro c ⟨he, _, _, hn⟩ hiff
  apply hn
  rw [ScienceJournal.exceptional_eq] at he
  intro ε hε
  apply frequently_atTop.mpr
  intro k
  obtain ⟨i, hi, hsmall⟩ := frequently_atTop.mp
    ((hiff.mp he).2.2.2 ε hε) k
  refine ⟨i+1, Nat.le_succ_of_le hi, ?_⟩
  rw [MandelbrotArea.Periods.critical_eq] at hsmall
  rw [Function.iterate_succ_apply, show MandelbrotArea.quad c 0 = c by simp [MandelbrotArea.quad]]
  exact hsmall

namespace ScienceJournal

theorem assemble
    (boundary : MeasureTheory.volume {c : ℂ | c ∈ frontier MandelbrotArea.M ∧
       MandelbrotArea.Periods.NoRenormalization c ∧ MandelbrotArea.Periods.CriticalRecurrent c ∧
       ¬ MandelbrotArea.Periods.Indifferent c} = 0)
    (transfer : MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
         MandelbrotArea.Periods.NoRenormalization c} = 0 →
       MeasureTheory.volume {c : ℂ | c ∈ MandelbrotArea.Periods.exceptional ∧
         ¬ MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0) :
    Branches :=
  ⟨neutral_null, nonrecurrent_null, boundary, transfer, interior_null⟩

end ScienceJournal

open MandelbrotArea MandelbrotArea.Periods

theorem ScienceJournal.Branches.boundary_null (b : ScienceJournal.Branches) :
    volume (frontier M) = 0 := (exceptional_null_iff.mp b.project_null).1

theorem ScienceJournal.Branches.grid (b : ScienceJournal.Branches) :
    Tendsto (fun n : ℕ => (36 - (Grid.outside n : ℝ)) - (Grid.inside n : ℝ))
      atTop (𝓝 0) :=
  gap_zero_iff.mpr b.project_null

theorem ScienceJournal.Branches.layer_sum (b : ScienceJournal.Branches) :
    HasSum (fun q ↦ volume.real (layer q)) (volume.real M) := by
  have h : volume.real exceptional = 0 := by
    rw [measureReal_def, b.project_null, ENNReal.toReal_zero]
  simpa only [h, sub_zero] using period_sum

theorem ScienceJournal.Branches.attracting_area (b : ScienceJournal.Branches) :
    volume.real attracting = volume.real M := by
  rw [attracting, ← Grid.sum_area, b.layer_sum.tsum_eq]

theorem ScienceJournal.Branches.component_sum (b : ScienceJournal.Branches) :
    HasSum (fun U : ↑components ↦ volume.real U.val) (volume.real M) := by
  rw [← b.attracting_area]
  exact RadialSum.Affine.component_total

theorem ScienceJournal.Branches.lambert_limit (b : ScienceJournal.Branches) :
    Tendsto (fun x ↦ 2 * L x - 4 * L (x^2)) (𝓝[<] 1) (𝓝 (volume.real M)) := by
  simpa only [b.layer_sum.tsum_eq] using lambert_endpoint

theorem ScienceJournal.Branches.radial_sum (b : ScienceJournal.Branches) :
    HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ scaledRadial w.val) (-2 * (volume.real M : ℂ)) := by
  have h := (moment_summable 0).hasSum
  rw [← b.attracting_area, ← moment_zero]
  simpa only [moment, pow_zero, one_mul] using h
