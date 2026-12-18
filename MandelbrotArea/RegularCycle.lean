module

public import MandelbrotArea.Transfer
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Noncriticality of the multiplier equations away from zero

The tangent vectors along a marked orbit and its multiplier satisfy
two triangular recurrences. The pole coefficients telescope their
logarithmic derivative.
-/

open Filter Set Function
open scoped Topology

namespace MandelbrotArea.Periods
noncomputable section

variable {c p : ℂ}

@[expose] public def tangent (c p u v : ℂ) : ℕ → ℂ × ℂ
  | 0 => (v,0)
  | i+1 => let w := tangent c p u v i
           (2*point c p i*w.1+u, 2*w.1*mulAt c p i+2*point c p i*w.2)

private lemma orbit_tangent {g h : ℂ → ℂ} {u v : ℂ}
    (eg : g 0 = c) (eh : h 0 = p) (dg : HasDerivAt g u 0) (dh : HasDerivAt h v 0) (i : ℕ) :
    HasDerivAt (fun t ↦ (orbit (g t) (h t) i).1) (tangent c p u v i).1 0 ∧
    HasDerivAt (fun t ↦ (orbit (g t) (h t) i).2) (tangent c p u v i).2 0 := by
  induction i with
  | zero => exact ⟨dh,hasDerivAt_const _ _⟩
  | succ i ih =>
    constructor
    · refine ((ih.1.fun_pow 2).fun_add dg).congr_deriv ?_
      simp only [eg,eh,(state _ _ _).1,tangent,point,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    · refine ((ih.1.const_mul 2).fun_mul ih.2).congr_deriv ?_
      simp only [eg,eh,(state _ _ _).1,tangent,point,mulAt]

public lemma tangent_eq (n : ℕ) (x : ℂ × ℂ) :
    fderiv ℂ (cycleSystem n) (c,p) x =
      ((tangent c p x.1 x.2 (n+1)).1 - x.2,(tangent c p x.1 x.2 (n+1)).2) := by
  have d (u : ℂ) : HasDerivAt (fun t : ℂ ↦ t*u) u 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).mul_const u
  have g := (d x.1).const_add c
  have h := (d x.2).const_add p
  have diff := (cycleSystem_analytic n (c,p)).differentiableAt.hasFDerivAt
  have der := diff.comp_hasDerivAt_of_eq 0 (g.prodMk h) (by simp)
  have b := orbit_tangent (c := c) (p := p) (by simp) (by simp) g h (n+1)
  exact der.unique ((b.1.fun_sub h).prodMk b.2)

private lemma telescope {q : ℕ} (ne : mulAt c p q ≠ 0) {b : ℕ → ℂ}
    (step : ∀ i < q, b i = 2*point c p i*b (i+1) + 1/point c p i)
    (u v : ℂ) (j : ℕ) (hj : j ≤ q) :
    (tangent c p u v j).2 / mulAt c p j + b j*(tangent c p u v j).1 =
      b 0*v + (∑ i ∈ Finset.range j, b (i+1))*u := by
  induction j with
  | zero => simp [tangent]
  | succ j ih =>
    have mx := earlier_nonzero ne j (by omega)
    have px := point_nonzero ne j hj
    rw [Finset.sum_range_succ,add_mul,← add_assoc,← ih (by omega),step j hj,
      tangent,mulAt_step]
    dsimp only
    field_simp
    ring

public lemma tangent_zero {q : ℕ} (v : ℂ) :
    (tangent c p 0 v q).1 = mulAt c p q * v := by
  induction q with
  | zero => simp [tangent,mulAt,orbit]
  | succ i ih => simp only [tangent,mulAt_step,ih,add_zero,mul_assoc]

public theorem regular_with_residue {n : ℕ} (l : mulAt c p (n+1) ≠ 1)
    (ne : mulAt c p (n+1) ≠ 0) {b : ℕ → ℂ} (close : b (n+1) = b 0)
    (step : ∀ i < n+1, b i = 2*point c p i*b (i+1) + 1/point c p i)
    (nz : (∑ i ∈ Finset.range (n+1), b (i+1)) ≠ 0) :
    Function.Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  let L := fderiv ℂ (cycleSystem n) (c,p)
  have ker (x : ℂ × ℂ) (hx : L x = 0) : x = 0 := by
    obtain ⟨u,v⟩ := x
    change fderiv ℂ (cycleSystem n) (c,p) (u,v) = ((0:ℂ),0) at hx
    rw [tangent_eq,Prod.mk.injEq,sub_eq_zero] at hx
    dsimp only at hx
    have t := telescope ne step u v (n+1) le_rfl
    rw [hx.1,hx.2,close,zero_div,zero_add] at t
    have eq := (mul_eq_zero.mp (add_eq_left.mp t.symm)).resolve_left nz
    subst u
    have e := hx.1
    rw [tangent_zero] at e
    have vv := (mul_eq_zero.mp (show (mulAt c p (n+1)-1)*v = 0 by
      rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr l)
    simp [vv]
  have inj : Injective L := fun x y h ↦
    sub_eq_zero.mp (ker (x-y) (by rw [map_sub,h,sub_self]))
  exact ⟨inj,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inj⟩

public theorem system_regular {n : ℕ} (a : Attracts c p (n+1)) (ne : mulAt c p (n+1) ≠ 0) :
    Function.Bijective (fderiv ℂ (cycleSystem n) (c,p)) := by
  obtain ⟨b,close,step,nz⟩ := transfer_residue a ne
  exact regular_with_residue (fun e ↦ (mulAt_small a).ne (by rw [e,norm_one])) ne close step nz

end
end MandelbrotArea.Periods
