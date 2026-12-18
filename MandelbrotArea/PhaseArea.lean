module

public import MandelbrotArea.InvariantArea
public import MandelbrotArea.BasinPieces
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Trapping all inverse disks in a single compact set

This uses every iterate of each point, so the sharp invariant
area bound applies to all pieces at once.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open MeasureTheory

@[expose] public def trappedSet (c : ℂ) := {z : ℂ | ∀ i : ℕ, ‖point c z i‖ ≤ 2}

public lemma trapped_compact (c : ℂ) : IsCompact (trappedSet c) := by
  have m : trappedSet c ⊆ closedBall (0:ℂ) 2 :=
    fun _ h ↦ mem_closedBall_zero_iff.mpr (h 0)
  refine (isCompact_closedBall _ _).of_isClosed_subset ?_ m
  simp only [trappedSet,ofPred_forall]
  have d : Continuous (quad c) := continuous_iff_continuousAt.mpr fun z ↦
    (quad_deriv c z).continuousAt
  exact isClosed_iInter fun i ↦ isClosed_le (d.iterate i).norm continuous_const

public lemma trapped_area (c : ℂ) : volume.real (trappedSet c) ≤ π := by
  apply QuadraticArea.bound (c := c) (trapped_compact _)
  intro z hz i
  exact hz (i+1)

public lemma Approaches.trapped (h : Approaches c p q z) (a : c ∈ M) (t : 0 < q)
    (l : IsPeriodicPt (quad c) q p) : z ∈ trappedSet c :=
  fun i ↦ (h.forth i).bounded a (NeutralCycle.bounded a t (l.apply_iterate i))

public lemma Cover.trapped {φ ψ : ℂ → ℂ} (a : Cover c p n U V φ ψ) {i : ℕ} (l : i ≤ n) :
    piece c n U ψ i ⊆ trappedSet c := by
  have e : IsPeriodicPt (quad c) (n+1) p := a.phase.cycle.fix
  exact fun _ t ↦ (a.arrives l t).trapped a.phase.cycle.mem a.phase.cycle.pos (e.apply_iterate _)

end
end MandelbrotArea.Periods.ReturnJet
