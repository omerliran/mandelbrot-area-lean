module

public import MandelbrotArea.RadialSumCandidateOddProfile
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.IntervalCases

/-!
# The period-four input from both the main cardioid and the period-two disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

public theorem two_unique (e : period U = 2) (f : period V = 2) : U = V := by
  have t : first ∈ Spectrum.families 2 := by
    rw [Spectrum.families_iff (by decide),first_period]
    apply one_dvd
  have a : ((Spectrum.families 2).erase first).card ≤ 1 := by
    rw [Finset.card_erase_of_mem t]
    have d := Spectrum.families_bound (by decide : 0 < 2)
    norm_num at d
    omega
  have b {T : ↑components} (h : period T = 2) :
      T ∈ (Spectrum.families 2).erase first := by
    rw [Finset.mem_erase,Ne,← only_first,Spectrum.families_iff (by decide),h]
    decide
  exact Finset.card_le_one.mp a _ (b e) _ (b f)

public theorem two_singleton (e : period U = 2) : Collar.block 2 = {U} := by
  ext V
  rw [Collar.mem_block,Finset.mem_singleton]
  exact ⟨fun h ↦ two_unique h e,fun h ↦ h.symm ▸ e⟩

public theorem two_area (e : period U = 2) : volume.real U.val = π/16 := by
  rw [← Interior.bulb_area,← layer_two,← Periods.area,Collar.area_block,two_singleton e,
    Finset.sum_singleton]

public theorem two_exists : ∃ U : ↑components, period U = 2 := by
  have e : (Collar.block 2).Nonempty := by
    by_contra t
    have d := Collar.area_block 2
    rw [Finset.not_nonempty_iff_eq_empty.mp t,Finset.sum_empty,Periods.area,layer_two,
      Interior.bulb_area] at d
    linarith [Real.pi_pos]
  exact e.imp fun _ v ↦ Collar.mem_block.mp v

private lemma choose_order (a : 1 < q) (b : q ∣ 4) : q = 2 ∨ q = 4 := by
  obtain ⟨d,e⟩ := b
  have t : q ≤ 4 := Nat.le_of_dvd (by decide) ⟨d,e⟩
  interval_cases q
  · exact Or.inl rfl
  · exact (show ¬3 ∣ 4 by decide) ⟨d,e⟩ |>.elim
  · exact Or.inr rfl

private def parentAt (U : ↑components) (w : ℂ) : ↑components :=
  if orderOf w = 2 then U else first

private lemma periodAt (e : period U = 2) (v : w ∈ nontrivial 4) :
    period (parentAt U w) * orderOf w = 4 := by
  obtain ⟨a,b⟩ := divisors (by decide : 0 < 4) v
  rcases choose_order a b with k|k
  · simp [parentAt,e,k]
  · simp [parentAt,first_period,k]

private lemma forced (e : period U = 2) (V : ↑components) (w : Turn)
    (f : Affine.target (V,w) ∈ Collar.block 4) :
    w.val ∈ nontrivial 4 ∧ parentAt U w.val = V := by
  obtain ⟨_,b⟩ := contact V w
  have t := (Collar.mem_block.mp f).symm.trans b.periods
  have d : orderOf w.val ∣ 4 := ⟨period V,t.trans (Nat.mul_comm _ _)⟩
  have a := (power (by decide : 0 < 4)).mpr ⟨w.property,d⟩
  refine ⟨a,?_⟩
  have r : period (parentAt U w.val) = period V :=
    Nat.eq_of_mul_eq_mul_right (zero_lt_one.trans w.property)
      ((periodAt e a).trans t)
  unfold parentAt at *
  split at r <;> rename_i h
  · rw [ite_eq_left h]
    exact two_unique e (r.symm.trans e)
  · rw [ite_eq_right h]
    exact (only_first.mp (r.symm.trans first_period)).symm

private lemma density (e : period U = 2) (v : w ∈ nontrivial 4) :
    π * slope w / 4^4 = inherited (satellite (parentAt U w) w) := by
  obtain ⟨a,b⟩ := divisors (by decide : 0 < 4) v
  let t : Turn := ⟨w,a⟩
  change π * slope w / 4^4 = inherited (Affine.target (parentAt U w,t))
  rw [inherited_edge,along]
  have n : U ≠ first := by rw [Ne,← only_first,e]; decide
  rcases choose_order a b with k|k
  · have p : w = -1 := (IsPrimitiveRoot.iff_orderOf.mpr k).eq_neg_one_of_two_right
    have r : slope w = 1 := by rw [p,Affine.slope]; norm_num
    rw [parentAt,ite_eq_left k,ite_eq_right n,two_area e,Affine.weight,
      show orderOf t.val = 2 from k,r]
    norm_num
    ring
  · rw [parentAt,ite_eq_right (show orderOf w ≠ 2 by omega),ite_eq_left rfl,transport,first_linear,
      Affine.weight,show orderOf t.val = 4 from k]
    change π * slope w / 4^4 = 1/((4:ℕ):ℝ)^4 * (π * slope w)
    norm_num
    ring

public theorem tangents : (∑ V ∈ Collar.block 4, inherited V) = π / 128 := by
  obtain ⟨U,e⟩ := two_exists
  have a : (∑ w ∈ nontrivial 4, π * slope w / 4^4) =
      ∑ V ∈ Collar.block 4, inherited V := by
    apply Finset.sum_of_injOn (fun w ↦ satellite (parentAt U w) w)
    · intro x v y g l
      have r := Affine.distinct
        (a₁:=(parentAt U x,⟨x,(divisors (by decide : 0 < 4) v).1⟩))
        (a₂:=(parentAt U y,⟨y,(divisors (by decide : 0 < 4) g).1⟩)) l
      exact congrArg (fun t : Edge ↦ t.2.val) r
    · intro w v
      obtain ⟨_,b⟩ := contact (parentAt U w) ⟨w,(divisors (by decide : 0 < 4) v).1⟩
      exact Collar.mem_block.mpr (b.periods.trans (periodAt e v))
    · intro V v g
      apply inherited_zero
      rintro ⟨⟨T,w⟩,rfl⟩
      obtain ⟨a,b⟩ := forced e T w v
      exact g ⟨w.val,a,by dsimp only; rw [b]; rfl⟩
    · exact fun _ v ↦ density e v
  rw [← a,← Finset.sum_div,← Finset.mul_sum,slope_sum (by decide : 1 < 4)]
  norm_num
  ring

public theorem balance : Affine.balance 4 = volume.real (layer 4) - π/128 := by
  unfold Affine.balance
  simp_rw [correction_eq]
  rw [Finset.sum_sub_distrib,tangents,← Periods.area,Collar.area_block]
  congr 1
  apply Finset.sum_congr rfl
  intro U e
  apply ite_eq_right
  intro t
  exact (show 4 ≠ 1 by decide) ((Collar.mem_block.mp e).symm.trans (only_first.mpr t))

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
