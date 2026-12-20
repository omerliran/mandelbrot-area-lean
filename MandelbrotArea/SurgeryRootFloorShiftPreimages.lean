module

public import MandelbrotArea.SurgeryRootFloorShiftInterior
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
# Nonconcentration descends from both inverse images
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

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

/-- Shift a collection of visits by one step. A neighborhood of a
noncritical point has bounded inverse derivative for this step. -/
public lemma Light.branch (s : InfiniteReturns c) (h : Light c x)
    (v : x ≠ 0) (e : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop, ∀ I : Finset ℕ,
    (∀ i ∈ I, 0 < i ∧ i ≤ n ∧ dist (critical i.pred c) x ≤ r) →
    (∑ i ∈ I, ‖dyn c i‖⁻¹) ≤ ε*weights c n := by
  have p := norm_pos_iff.mpr v
  obtain ⟨R,b,H⟩ := h (ε*‖x‖) (by positivity)
  refine ⟨min R (‖x‖/2),by positivity,?_⟩
  filter_upwards [H] with n f I a
  have step (i) (t : i ∈ I) : i.pred+1=i := Nat.succ_pred_eq_of_pos (a i t).1
  have F : InjOn Nat.pred (I : Set ℕ) := by
    intro i h j l d
    exact (step i h).symm.trans ((congrArg (·+1) d).trans (step j l))
  have T := f (I.image Nat.pred) (by
    intro j t
    obtain ⟨i,l,rfl⟩ := Finset.mem_image.mp t
    exact ⟨Nat.le_trans (Nat.pred_le i) (a i l).2.1,(le_min_iff.mp (a i l).2.2).1⟩)
  rw [Finset.sum_image F] at T
  apply le_of_mul_le_mul_left _ p
  rw [Finset.mul_sum,show ‖x‖*(ε*weights c n)=ε*‖x‖*weights c n by ring]
  apply le_trans _ T
  apply Finset.sum_le_sum
  intro i t
  have L : ‖x‖ ≤ 2*‖critical i.pred c‖ := by
    have B := (le_min_iff.mp (a i t).2.2).2
    rw [dist_comm,dist_eq_norm] at B
    linarith only [B,norm_sub_norm_le x (critical i.pred c)]
  have M : ‖dyn c i‖ = 2*‖critical i.pred c‖*‖dyn c i.pred‖ := by
    simpa only [step i t] using (Rescaling.critical_step c i.pred)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (norm_pos_iff.mpr (s.nonzero _))
    (norm_pos_iff.mpr (s.nonzero _)),one_mul,M]
  exact mul_le_mul_of_nonneg_right L (norm_nonneg _)

public theorem Light.both (s : InfiniteReturns c) (h : Light c x) (g : Light c (-x)) :
    Light c (quad c x) := by
  by_cases k : x = 0
  · rw [k,show quad c 0 = c by simp [quad]]
    exact postcritical s 0
  intro ε e
  obtain ⟨r,p,F⟩ := h.branch s k (half_pos e)
  obtain ⟨R,q,G⟩ := g.branch s (neg_ne_zero.mpr k) (half_pos e)
  have d : 0 < dist c (quad c x) := dist_pos.mpr fun v ↦
    k (sq_eq_zero_iff.mp (add_eq_right.mp (show x^2+c=c from v.symm)))
  refine ⟨min (r*R) (dist c (quad c x)/2),by positivity,?_⟩
  filter_upwards [F,G] with n u v I a
  have l (i) (t : i ∈ I) : 0 < i := by
    cases i with
    | zero => exact False.elim ((half_lt_self d).not_ge (le_min_iff.mp (a 0 t).2).2)
    | succ i => exact Nat.succ_pos _
  let f := fun i : ℕ ↦ dist (critical i.pred c) x ≤ r
  rw [← Finset.sum_filter_add_sum_filter_not I f,
    show ε*weights c n = ε/2*weights c n + ε/2*weights c n by ring]
  apply add_le_add
  · apply u
    intro i b
    obtain ⟨t,z⟩ := Finset.mem_filter.mp b
    exact ⟨l i t,(a i t).1,z⟩
  apply v
  intro i b
  obtain ⟨t,z⟩ := Finset.mem_filter.mp b
  refine ⟨l i t,(a i t).1,?_⟩
  have A : dist (critical i.pred c) x * dist (critical i.pred c) (-x) =
      dist (critical i c) (quad c x) := by
    have y : critical i c = quad c (critical i.pred c) := by
      change critical i c = critical (i.pred+1) c
      rw [show i.pred+1 = i from Nat.succ_pred_eq_of_pos (l i t)]
    rw [y,dist_eq_norm,dist_eq_norm,dist_eq_norm,← norm_mul]
    congr 1
    unfold quad
    ring
  by_contra! W
  exact (lt_of_le_of_lt (mul_le_mul_of_nonneg_left W.le p.le)
    (mul_lt_mul_of_pos_right (lt_of_not_ge z) (q.trans W))).not_ge
    (A.trans_le (le_min_iff.mp (a _ t).2).1)

end
end MandelbrotArea.Periods.Surgery.RootFloor
