module

public import MandelbrotArea.ParabolicValue
public import MandelbrotArea.BoundaryLift
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic

/-!
# Regularity of the marked equations at full-period parabolic points

The quadratic term in the return cannot vanish. Otherwise one can
balance the simple parts of a differential with double poles at the cycle.
The linearized equations are triangular at multiplier one.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {q n : ℕ} {c p : ℂ}

namespace Orbit
variable (h : Orbit c p q)
include h

public theorem second (v : ℂ) (j : ℕ) (l : j ≤ q) :
    (tangent c p 0 v j).2 / mulAt c p j =
      (∑ i ∈ Finset.range j, mulAt c p i / point c p i)*v := by
  induction j with
  | zero => simp [tangent]
  | succ j ih =>
    have t := earlier_nonzero h.nonzero j (by omega)
    have s := point_nonzero h.nonzero j l
    rw [Finset.sum_range_succ,add_mul,← ih (by omega),tangent,mulAt_step]
    dsimp only
    rw [tangent_zero]
    field_simp
    ring

public theorem curvature (e : mulAt c p q = 1)
    (early : ∀ i, 0 < i → i < q → point c p i ≠ p) :
    (∑ i ∈ Finset.range q, mulAt c p i / point c p i) ≠ 0 := by
  let S (j) := ∑ i ∈ Finset.range j, mulAt c p i / point c p i
  let A := ∑ i ∈ Finset.range q, 1 / mulAt c p (i+1)
  let T := ∑ i ∈ Finset.range q, S (i+1) / mulAt c p (i+1)
  let b i := (T/A-S i)/mulAt c p i
  intro l
  have m : b q = b 0 := by
    have x : S q = 0 := l
    have y : S 0 = 0 := by simp [S]
    simp [b,e,x,y,show mulAt c p 0 = 1 from rfl]
  have step (i) (hi : i < q) :
      b i = 2*point c p i*b (i+1) + 1/point c p i := by
    have t := earlier_nonzero h.nonzero i hi.le
    have v := point_nonzero h.nonzero i hi
    have a : S (i+1) = S i + mulAt c p i / point c p i := Finset.sum_range_succ _ _
    unfold b
    rw [mulAt_step,a]
    field_simp
    ring
  have z : (∑ i ∈ Finset.range q, b (i+1)) = 0 := by
    have k (i) : b i = (T/A)*(1/mulAt c p i) - S i/mulAt c p i := by
      unfold b
      rw [sub_div,mul_one_div]
    simp_rw [k]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,div_mul_cancel₀ T (h.sum_ne e early)]
    exact sub_self _
  exact h.no_invariant b (balanced_transfer h.inside h.periodic
    (fun i _ ↦ avoids h.inside h.pos h.periodic i) h.nonzero m step z)

omit h in
public theorem parabolic_regular (a : Orbit c p (n+1)) (e : mulAt c p (n+1) = 1)
    (early : ∀ i, 0 < i → i < n+1 → point c p i ≠ p) :
    Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  let L := fderiv ℂ (cycleSystem n) (c,p)
  have ker (x : ℂ × ℂ) (hx : L x = 0) : x = 0 := by
    obtain ⟨u,v⟩ := x
    change fderiv ℂ (cycleSystem n) (c,p) (u,v) = ((0:ℂ),0) at hx
    rw [tangent_eq,Prod.mk.injEq,sub_eq_zero] at hx
    dsimp only at hx
    have m := a.first u v (n+1) le_rfl
    rw [hx.1,e,div_one] at m
    have t := (mul_eq_zero.mp (add_eq_left.mp m.symm)).resolve_left (a.sum_ne e early)
    subst u
    have w := a.second v (n+1) le_rfl
    rw [hx.2,zero_div] at w
    have r := (mul_eq_zero.mp w.symm).resolve_left (a.curvature e early)
    simp [r]
  have inj : Injective L := fun x y h ↦
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩

end Orbit

end NeutralCycle

end
end MandelbrotArea.Periods
