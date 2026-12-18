module

public import MandelbrotArea.BlockBounded
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dynamic and parameter derivatives of a return

The two derivatives are propagated together. Along the expanding
part, a definite surplus in the parameter derivative absorbs each
inhomogeneous term. This prevents cancellation for every block length.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

public lemma linear_expand (L : (ℂ × ℂ) →L[ℂ] ℂ) (s u : ℂ) :
    L (s,u) = L (1,0)*s + L (0,1)*u := by
  have e : (s,u) = s • ((1,0) : ℂ × ℂ) + u • ((0,1) : ℂ × ℂ) := by ext <;> simp
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

namespace Window

variable (W : Window) (s u : ℂ)

@[expose] public def beta := fderiv ℂ (fun x : ℂ × ℂ ↦ W.flat x.1 x.2) (s,u) (1,0)
@[expose] public def alpha := fderiv ℂ (fun x : ℂ × ℂ ↦ W.flat x.1 x.2) (s,u) (0,1)

@[expose] public def tangent (i : ℕ) :=
  fderiv ℂ (fun x : ℂ × ℂ ↦ W.spine x.1 x.2 i) (s,0)

@[expose] public def U (i : ℕ) := W.tangent s i (1,0)
@[expose] public def V (i : ℕ) := W.tangent s i (0,1)

@[expose] public def factor (i : ℕ) :=
  W.alpha s ((W.spine s 0 i)^2) * (2*W.spine s 0 i)

public lemma dir (i : ℕ) (a b : ℂ) :
    HasDerivAt (fun z : ℂ ↦ W.spine (s+z*a) (z*b) i) (W.tangent s i (a,b)) 0 := by
  have d (x : ℂ) : HasDerivAt (fun z : ℂ ↦ z*x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).mul_const x
  exact (W.spine_entire i (s,0)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (((d a).const_add s).prodMk (d b)) (by simp)

public lemma tangent_next (i : ℕ) (a b : ℂ) :
    W.tangent s (i+1) (a,b) =
      W.beta s ((W.spine s 0 i)^2)*a+W.factor s i*W.tangent s i (a,b) := by
  have d : HasDerivAt (fun z : ℂ ↦ s+z*a) a 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const a).const_add s
  have y := (W.flat_entire (s,(W.spine s 0 i)^2)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (d.prodMk ((W.dir s i a b).fun_pow 2)) (by simp)
  simp only [Function.comp_def,zero_mul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at y
  have f := W.dir s (i+1) a b
  simp only [spine_next,F] at f
  rw [f.unique y,linear_expand]
  unfold beta factor alpha
  ring

public lemma U_next (i : ℕ) :
    W.U s (i+1) = W.beta s ((W.spine s 0 i)^2)+W.factor s i*W.U s i := by
  rw [U,U,tangent_next,mul_one]

public lemma V_next (i : ℕ) : W.V s (i+1) = W.factor s i*W.V s i := by
  rw [V,V,tangent_next,mul_zero,zero_add]

variable {W s u}

public lemma Good.partial_bounds (g : W.Good) (hs : ‖s‖ ≤ 3) (hu : ‖u‖ ≤ 12) :
    (99/100 ≤ ‖W.beta s u‖ ∧ ‖W.beta s u‖ ≤ 101/100) ∧
      99/100 ≤ ‖W.alpha s u‖ ∧ ‖W.alpha s u‖ ≤ 101/100 := by
  have maps : MapsTo W.err (ball (s,u) 1) (closedBall (W.err (s,u)) (1/500)) := by
    rintro ⟨a,b⟩ h
    rw [mem_ball,dist_eq_norm,Prod.norm_def,max_lt_iff] at h
    change ‖a-s‖ < 1 ∧ ‖b-u‖ < 1 at h
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [g.approx a b (by linarith [norm_sub_norm_le a s]) (by linarith [norm_sub_norm_le b u]),
        g.approx s u (by linarith) (by linarith)])
  have le := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun p _ ↦ (W.err_entire p).differentiableAt.differentiableWithinAt) maps zero_lt_one
  have b (p : ℂ × ℂ) (hn : ‖p‖ = 1) (hp : p.1+p.2 = 1) :
      let x := fderiv ℂ (fun z : ℂ × ℂ ↦ W.flat z.1 z.2) (s,u) p
      99/100 ≤ ‖x‖ ∧ ‖x‖ ≤ 101/100 := by
    have small : ‖fderiv ℂ W.err (s,u) p‖ ≤ 1/500 := by
      simpa only [hn,mul_one,div_one] using
        ((fderiv ℂ W.err (s,u)).le_opNorm p).trans (mul_le_mul_of_nonneg_right le (norm_nonneg p))
    have a := (W.flat_entire (s,u)).differentiableAt.hasFDerivAt
    have e := (a.fun_sub (hasFDerivAt_fst.fun_add hasFDerivAt_snd)).fderiv
    unfold err at small
    rw [e] at small
    change ‖fderiv ℂ (fun z : ℂ × ℂ ↦ W.flat z.1 z.2) (s,u) p-(p.1+p.2)‖ ≤ _ at small
    rw [hp] at small
    generalize fderiv ℂ (fun z : ℂ × ℂ ↦ W.flat z.1 z.2) (s,u) p = x at *
    have hi := norm_sub_norm_le x 1
    have lo := norm_sub_norm_le (1:ℂ) x
    rw [norm_sub_rev,norm_one] at lo
    rw [norm_one] at hi
    constructor <;> linarith
  exact ⟨b (1,0) (by simp [Prod.norm_def]) (by simp),b (0,1) (by simp [Prod.norm_def]) (by simp)⟩

end Window

end
end MandelbrotArea.Periods.Renorm
