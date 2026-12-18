module

public import MandelbrotArea.LogarithmicLift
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

/-!
# A single omitted value and the number of distinct zeros
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {G : ℂ → ℂ} {R : ℝ}

/-- Schottky at the midpoint of two symmetric omitted values. -/
public lemma symmetric (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R) (e : F a = 0)
    (u : z ≠ 0) (t : ∀ x ∈ ball a R, F x ≠ z ∧ F x ≠ -z) :
    R * ‖deriv F a‖ ≤ 6336 * ‖z‖ := by
  let f := fun x ↦ (F x - z) / (F x + z)
  have m : a ∈ ball a R := mem_ball_self p
  have s (x) (h : x ∈ ball a R) : F x + z ≠ 0 := by
    simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (t _ h).2
  have v : AnalyticOnNhd ℂ f (ball a R) :=
    fun x h ↦ ((d _ h).sub analyticAt_const).div ((d _ h).add analyticAt_const) (s _ h)
  have j := Schottky.schottky v p
    (fun x h ↦ div_ne_zero (sub_ne_zero.mpr (t _ h).1) (s _ h)) (by
      intro x h b
      have q := (div_eq_one_iff_eq (s x h)).mp b
      exact u (by linear_combination -q/2))
  have k := (d _ m).differentiableAt.hasDerivAt
  have q : deriv f a = 2 * deriv F a / z := by
    rw [show deriv f a = _ from ((k.sub_const z).div (k.add_const z) (s _ m)).deriv,e,zero_add,zero_sub]
    field_simp [u]
    ring
  have y : ‖f a‖ = 1 := by
    unfold f
    rw [e,zero_sub,zero_add,norm_div,norm_neg,div_self (norm_ne_zero_iff.mpr u)]
  rw [y,Real.log_one,abs_zero,q,norm_div,norm_mul,show ‖(2:ℂ)‖=2 by norm_num,
    ← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr u)] at j
  linarith only [j]

/-- Each attained logarithmic level produces a different zero, even
when the same point is a multiple root. -/
public lemma different_level (E : Finset ℂ) (G : ℂ → ℂ) :
    ∃ k : ℕ, k ≤ E.card ∧ (k:ℝ)*(2*π) ∉ E.image (fun x ↦ ‖G x‖) := by
  classical
  by_contra! h
  let v := fun k : ℕ ↦ (k:ℝ)*(2*π)
  have i : Injective v := by
    intro j k e
    exact_mod_cast mul_right_cancel₀ (by positivity : 2*π ≠ 0) e
  have q : (Finset.range (E.card+1)).image v ⊆ E.image (fun x ↦ ‖G x‖) := by
    intro x m
    obtain ⟨k,s,rfl⟩ := Finset.mem_image.mp m
    exact h k (Nat.le_of_lt_succ (Finset.mem_range.mp s))
  have r := (Finset.card_le_card q).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ i,Finset.card_range] at r
  exact (Nat.lt_succ_self _).not_ge r

public theorem finite_zero (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (v : ∀ x ∈ ball a R, F x ≠ 1)
    (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = 0 → x ∈ E) :
    R*‖deriv F a‖ ≤ 12672*π*E.card := by
  have y := mem_ball_self (x:=a) p
  have t : AnalyticOnNhd ℂ (fun x ↦ 1-F x) (ball a R) :=
    fun x q ↦ analyticAt_const.sub (d x q)
  obtain ⟨G,b,i,h⟩ := t.exists_log (fun x q ↦ sub_ne_zero.mpr (v x q).symm)
  have w : G a = 0 := by simpa [e] using i
  have k := ((Complex.hasDerivAt_exp _).comp a (b a y).differentiableAt.hasDerivAt)
    |>.congr_of_eventuallyEq (f₁ := fun x ↦ 1-F x) (by
      filter_upwards [ball_mem_nhds a p] with x g using h x g)
  have s := k.unique ((d a y).differentiableAt.hasDerivAt.const_sub 1)
  rw [w,Complex.exp_zero,one_mul] at s
  obtain ⟨j,l,r⟩ := different_level E G
  let z := (j:ℂ) * (2*π*Complex.I)
  have n : ‖z‖ = (j:ℝ)*(2*π) := by simp [z]
  have f (x) (u : x ∈ ball a R) (g : ‖G x‖ = ‖z‖) (q : Complex.exp (G x) = 1) :
      False := by
    apply r
    have a' := h x u
    rw [q] at a'
    exact Finset.mem_image.mpr ⟨x,m x u (by simpa using a'),g.trans n⟩
  have nz : z ≠ 0 := fun q ↦ f a y (by rw [w,q]) (by rw [w,Complex.exp_zero])
  have ez : Complex.exp z = 1 := by
    simp [z]
  have ans := symmetric b p w nz (by
    intro x u
    exact ⟨fun q ↦ f _ u (congrArg norm q) (q.symm ▸ ez),
      fun q ↦ f _ u (by rw [q,norm_neg]) (by rw [q,Complex.exp_neg,ez,inv_one])⟩)
  rw [s,norm_neg,n] at ans
  have g : (j:ℝ) ≤ E.card := by exact_mod_cast l
  linarith only [ans,mul_le_mul_of_nonneg_left g Real.pi_pos.le]

/-- A single moving target suffices. It can depend holomorphically on
the parameter and need only be small at the chosen zero. -/
public theorem moving (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (u : AnalyticOnNhd ℂ G (ball a R))
    (nz : ∀ x ∈ ball a R, G x ≠ 0) (v : ∀ x ∈ ball a R, F x ≠ G x)
    (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = 0 → x ∈ E) :
    R*‖deriv F a‖ ≤ 12672*π*E.card*‖G a‖ := by
  let V := fun t ↦ F t / G t
  have h : AnalyticOnNhd ℂ V (ball a R) := fun x w ↦ (d x w).div (u x w) (nz x w)
  have k := finite_zero h p (by simp [V,e])
    (fun x w y ↦ v x w ((div_eq_one_iff_eq (nz x w)).mp y)) E
    (fun x w y ↦ m x w ((div_eq_zero_iff.mp y).resolve_right (nz x w)))
  have s := mem_ball_self (x:=a) p
  have t := nz a s
  have b : deriv V a = deriv F a / G a := by
    rw [show deriv V a = _ from (((d _ s).differentiableAt.hasDerivAt).div
      ((u _ s).differentiableAt.hasDerivAt) t).deriv,e,zero_mul,sub_zero]
    field_simp
  rwa [b,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr t)] at k

/-- With at most N distinct zeros the image covers a round disk, whether
or not an inverse branch exists on it. -/
public theorem sheet_free_disk (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = 0 → x ∈ E) :
    ball 0 (R*‖deriv F a‖/(12672*π*E.card)) ⊆ F '' ball a R := by
  intro z t
  by_contra s
  have nz : z ≠ 0 := fun q ↦ s ⟨a,mem_ball_self p,e.trans q.symm⟩
  have h := moving d p e (G:=fun _ ↦ z) analyticOnNhd_const (fun _ _ ↦ nz)
    (fun x u b ↦ s ⟨x,u,b⟩) E m
  have b : 0 < E.card := Finset.card_pos.mpr ⟨a,m _ (mem_ball_self p) e⟩
  exact ((lt_div_iff₀ (by positivity)).mp (mem_ball_zero_iff.mp t)).not_ge
    (h.trans_eq (mul_comm ..))

end
end MandelbrotArea.Periods.Distortion
