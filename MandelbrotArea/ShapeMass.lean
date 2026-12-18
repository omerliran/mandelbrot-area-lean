module

public import MandelbrotArea.ShapeSelectedArea
public import MandelbrotArea.Moments
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Global bounds and exact mass of the scaled attracting layers
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def localArea (H : ↑components) (k : ℕ) :=
  volume.real (slice H k)

public lemma slice_disjoint (H : ↑components) :
    Pairwise (Disjoint on slice H) := by
  intro i j e
  have d : period H*i ≠ period H*j := fun h ↦ e (Nat.eq_of_mul_eq_mul_left (period_pos H) h)
  refine disjoint_left.mpr ?_
  intro s u v
  exact disjoint_left.mp (layer_disjoint d) (show lift H s ∈ layer (period H*i) from u.2) v.2

public lemma local_sum (H : ↑components) :
    HasSum (localArea H) (volume.real (⋃ k, slice H k)) ∧
    volume.real (⋃ k, slice H k) ≤ volume.real (closedBall (0:ℂ) 4) := by
  have s : (⋃ k, slice H k) ⊆ closedBall 0 4 :=
    iUnion_subset fun _ ↦ inter_subset_left.trans (domain_bounded H)
  have n : volume (⋃ k, slice H k) ≠ ⊤ := measure_ne_top_of_subset s measure_closedBall_lt_top.ne
  refine ⟨?_,measureReal_mono s measure_closedBall_lt_top.ne⟩
  rw [measure_iUnion (slice_disjoint H) (slice_measurable H)] at n
  rw [measureReal_def,measure_iUnion (slice_disjoint H) (slice_measurable H)]
  have t := (ENNReal.summable_toReal n).hasSum
  have g (i : ℕ) : volume (slice H i) ≠ ⊤ := measure_ne_top_of_subset
    (inter_subset_left.trans (domain_bounded H)) measure_closedBall_lt_top.ne
  rw [ENNReal.tsum_toReal_eq g]
  exact t

public lemma complete (m : Step H 4 (1/4)) :
    HasSum (localArea H) (volume.real (attractors H)) := by
  rw [← union_slices m]; exact (local_sum H).1

public lemma original_sum :
    HasSum Periods.area (volume.real attracting) ∧
    volume.real attracting ≤ volume.real (closedBall (0:ℂ) 4) := by
  have a : attracting ⊆ closedBall 0 4 := fun _ h ↦
    mem_closedBall_zero_iff.mpr ((critical_bound (all_subset h) 0).trans (by norm_num))
  refine ⟨?_,measureReal_mono a measure_closedBall_lt_top.ne⟩
  rw [attracting,← Grid.sum_area]
  exact area_sum.hasSum

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
