module

public import MandelbrotArea.BandBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Quantitative separation of branches with different periods

Compare two normalized critical orbits up to the shorter first return.
One orbit is close to zero and the other still satisfies the annular test.
Pulling this difference back gives a bound on parameter separation.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


public structure Seated (W : Window) (m : ℕ) (s : ℂ) : Prop where
  annulus : Annulus W s m
  hit : ‖W.Z s m‖ ≤ 1/10

variable {W : Window} {m n i : ℕ} {s w z u c : ℂ}

public lemma Window.param_inj (W : Window) : Injective W.param := by
  intro x y h
  exact mul_left_cancel₀ W.tp (add_left_cancel h)

public lemma Window.dist_param (W : Window) (s w : ℂ) :
    dist (W.param s) (W.param w) = ‖W.t‖*‖s-w‖ := by
  rw [dist_eq_norm,Window.param,Window.param,add_sub_add_left_eq_sub,← mul_sub,norm_mul]

public lemma Run.last_D (A : Run W) : A.D A.m = 2*‖A.ρ‖ + ‖A.τ‖ := by
  rw [Run.D,A.L_last,Run.τ,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr A.moves)]
  ring

public lemma Branch.seated (b : Branch W m s) (p : c ∈ b.child.box) :
    ∃ z, c = W.param z ∧ ‖z-s‖ ≤ 1/100000 ∧ Seated W m z ∧ Band c W.q m := by
  obtain ⟨z,hz,r,k,t⟩ := b.coordinate p
  refine ⟨z,hz,k,⟨(hz ▸ t : Band (W.param z) W.q m).annulus b.good r,?_⟩,t⟩
  obtain ⟨w,h,e⟩ := p
  rw [b.params,hz] at e
  rw [← W.param_inj e]
  have u := mem_closedBall_zero_iff.mp h
  have a := b.pass.displaced (by linarith : ‖w‖ ≤ 7) (by norm_num : ‖(0:ℂ)‖ ≤ 16)
    (le_refl b.run.m)
  rw [Run.diff,mul_zero,Run.last_D] at a
  change ‖W.Z (s+b.run.τ*w) m-W.Z s m‖ ≤ _ at a
  rw [b.hit,sub_zero] at a
  linarith [b.thin,b.pass.rho_tiny]

namespace Seated
variable (a : Seated W m s) (b : Seated W n w)
include a b

public lemma propagate (p : i ≤ m) (q : i ≤ n) :
    ‖W.Z s i-W.Z w i‖ ≤ 8^(i+1)*‖s-w‖ := by
  have g := a.annulus.good
  induction i with
  | zero =>
    have e := g.F_upper a.annulus.inside b.annulus.inside
      (by norm_num : ‖(0:ℂ)‖ ≤ 3) (by norm_num : ‖(0:ℂ)‖ ≤ 3)
    rw [sub_self,norm_zero,mul_zero,add_zero] at e
    unfold Window.Z
    rw [Window.spine_start,Window.spine_start,Window.start,Window.start,zero_add,pow_one]
    linarith [norm_nonneg (s-w)]
  | succ i ih =>
    have r := (a.annulus.range i p).2
    have t := (b.annulus.range i q).2
    have v := g.F_upper a.annulus.inside b.annulus.inside
      (by linarith : ‖W.Z s i‖ ≤ 3) (by linarith : ‖W.Z w i‖ ≤ 3)
    rw [Window.Z_sq,Window.Z_sq]
    change ‖W.F s (W.Z s i)-W.F w (W.Z w i)‖ ≤ _
    have k : ‖W.Z s i+W.Z w i‖ ≤ 26/5 := by linarith [norm_add_le (W.Z s i) (W.Z w i)]
    have l := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)
      (n := i+1)) (norm_nonneg (s-w))
    rw [pow_succ _ (i+1)]
    linarith [mul_le_mul_of_nonneg_right k (norm_nonneg (W.Z s i-W.Z w i)),
      ih (by omega) (by omega),norm_nonneg (s-w)]

public lemma separate (p : m < n) : 1/8^(m+2) ≤ ‖s-w‖ := by
  have v := a.propagate b (le_refl m) p.le
  have t := norm_sub_norm_le (W.Z w m) (W.Z s m)
  rw [norm_sub_rev] at t
  rw [div_le_iff₀ (by positivity),pow_succ _ (m+1)]
  linarith [a.hit,(b.annulus.range m p).1]

end Seated

end
end MandelbrotArea.Periods.Renorm
