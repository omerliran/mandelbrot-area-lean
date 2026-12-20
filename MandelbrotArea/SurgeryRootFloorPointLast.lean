module

public import MandelbrotArea.SurgeryRootFloorPointOccupation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# A comparison for the last visit near any point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

/-- The last visit cannot be discarded. Either its individual
weight is bounded, or a comparable earlier visit has room for
an entire forward copy. -/
public theorem AtSample.last (H : AtSample c x m r) (s : InfiniteReturns c)
    (p : 0 < r) (e : r ≤ 1) (b : dist (critical n c) x ≤ r/2) :
    ‖dyn c n‖⁻¹ ≤ 64/r ∨
    ‖dyn c n‖⁻¹*from_point c x m ≤ 16*weights c n := by
  have v := norm_pos_iff.mpr (s.nonzero n)
  rw [← one_div,div_le_div_iff₀ v p,one_mul]
  rcases le_or_gt r (64*‖dyn c n‖) with u|u
  · exact Or.inl u
  right
  rw [one_div]
  obtain ⟨j,_,l,w,Y,_⟩ := Rotor.short_step (no_short s n)
    (by linarith only [u,e,v])
  have G : dist (critical n c) c ≤ 4 := by
    rw [dist_eq_norm]
    have q : ‖c‖ ≤ 2 := critical_bound s.exceptional_mem.1 0
    linarith only [q,critical_bound s.exceptional_mem.1 n,norm_sub_le (critical n c) c]
  have Z : dist (critical j c) x ≤ r := by
    linarith only [Y,dist_triangle (critical j c) (critical n c) x,b,u,
      mul_le_mul_of_nonneg_left G v.le]
  have L₀ := H.occupation (by linarith only [p,b] : dist (critical n c) x ≤ r)
    (I:={j}) (fun i t ↦ by rw [Finset.mem_singleton.mp t]; exact ⟨l,Z⟩)
  rw [Finset.sum_singleton] at L₀
  have J : ‖dyn c n‖⁻¹ ≤ 8*‖dyn c j‖⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ v (norm_pos_iff.mpr (s.nonzero j)),one_mul]
    exact w
  have M : 0 ≤ from_point c x m := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith only [L₀,mul_le_mul_of_nonneg_right J M]

end
end MandelbrotArea.Periods.Surgery.RootFloor
