module

public import MandelbrotArea.DistortionOmission
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Controlling a graph that omits one sign and meets the other only finitely often
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Distortion
noncomputable section

variable {a c z x w : ℂ} {p q r s t u v b d D K L M A B ε : ℝ}
  {i j n m : ℕ} {κ f g E W : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {U S : Set ℂ}
  {F : ℂ → ℂ} {γ : ℝ → ℂ} {φ ψ : ℝ → ℝ}

variable {R : ℝ}

open scoped ComplexConjugate

/-- A quantitative form for two omitted values on a vertical line. -/
public lemma vertical (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (u : 1 ≤ ‖z‖) (v : ‖F a‖ ≤ 1) (r : conj (F a) = F a) (i : conj z = -z)
    (t : ∀ x ∈ ball a R, F x ≠ z ∧ F x ≠ -z) :
    R*‖deriv F a‖ ≤ 25344*‖z‖ := by
  let f := fun x ↦ (F x - z) / (F x + z)
  have m : a ∈ ball a R := mem_ball_self p
  have nz := norm_pos_iff.mp (zero_lt_one.trans_le u)
  have s (x) (h : x ∈ ball a R) : F x + z ≠ 0 := by
    simpa only [sub_neg_eq_add] using sub_ne_zero.mpr (t _ h).2
  have h : AnalyticOnNhd ℂ f (ball a R) :=
    fun x w ↦ ((d _ w).sub analyticAt_const).div ((d _ w).add analyticAt_const) (s _ w)
  have j := Schottky.schottky h p
    (fun x w ↦ div_ne_zero (sub_ne_zero.mpr (t _ w).1) (s _ w)) (by
      intro x w b
      have q := (div_eq_one_iff_eq (s x w)).mp b
      exact nz (by linear_combination -q/2))
  have k := (d _ m).differentiableAt.hasDerivAt
  have q : deriv f a = 2 * deriv F a * z / (F a + z)^2 := by
    rw [show deriv f a = _ from ((k.sub_const z).div (k.add_const z) (s _ m)).deriv]
    ring
  have y : ‖f a‖ = 1 := by
    have x := Complex.norm_conj (F a + z)
    rw [map_add,r,i,← sub_eq_add_neg] at x
    unfold f
    rw [norm_div,x,div_self (norm_ne_zero_iff.mpr (s _ m))]
  rw [y,Real.log_one,abs_zero,q,norm_div,norm_mul,norm_mul,norm_pow,
    show ‖(2:ℂ)‖=2 by norm_num,← mul_div_assoc,div_le_iff₀
    (sq_pos_of_pos (norm_pos_iff.mpr (s a m)))] at j
  have b : ‖F a+z‖ ≤ 2*‖z‖ := (norm_add_le ..).trans (by linarith only [v,u])
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le u)
  linarith only [j,pow_le_pow_left₀ (norm_nonneg _) b 2]

public lemma shifted_level (E : Finset ℂ) (G : ℂ → ℂ) :
    ∃ k : ℕ, 0 < k ∧ k ≤ E.card+1 ∧ (k:ℝ)*(2*π) ∉ E.image (fun x ↦ ‖G x‖) := by
  classical
  by_contra! h
  let v := fun k : ℕ ↦ ((k+1:ℕ):ℝ)*(2*π)
  have i : Injective v := by
    intro j k e
    have u : j+1 = k+1 := by
      exact_mod_cast mul_right_cancel₀ (by positivity : 2*π ≠ 0) e
    exact Nat.succ.inj u
  have q : (Finset.range (E.card+1)).image v ⊆ E.image (fun x ↦ ‖G x‖) := by
    intro x m
    obtain ⟨k,s,rfl⟩ := Finset.mem_image.mp m
    exact h (k+1) (Nat.succ_pos _) (Finset.mem_range.mp s)
  have r := (Finset.card_le_card q).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ i,Finset.card_range] at r
  exact (Nat.lt_succ_self _).not_ge r

/-- The number of zeros of F need not be known. The individual
points where F takes the opposite sign are counted without multiplicity. -/
public theorem opposite (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (v : ∀ x ∈ ball a R, F x ≠ 1)
    (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = -1 → x ∈ E) :
    R*‖deriv F a‖ ≤ 50688*π*((E.card:ℝ)+1) := by
  have y := mem_ball_self (x:=a) p
  have t : AnalyticOnNhd ℂ (fun x ↦ 1-F x) (ball a R) :=
    fun x q ↦ analyticAt_const.sub (d x q)
  obtain ⟨g,b,i,h⟩ := t.exists_log (fun x q ↦ sub_ne_zero.mpr (v x q).symm)
  have w : g a = 0 := by simpa [e] using i
  have k := ((Complex.hasDerivAt_exp _).comp a (b a y).differentiableAt.hasDerivAt)
    |>.congr_of_eventuallyEq (f₁ := fun x ↦ 1-F x) (by
      filter_upwards [ball_mem_nhds a p] with x l using h x l)
  have s := k.unique ((d a y).differentiableAt.hasDerivAt.const_sub 1)
  rw [w,Complex.exp_zero,one_mul] at s
  let G := fun x ↦ g x - (Real.log 2:ℂ)
  have an : AnalyticOnNhd ℂ G (ball a R) := fun x q ↦ (b x q).sub analyticAt_const
  have da : deriv G a = -deriv F a := by
    rw [show deriv G a = _ from ((b a y).differentiableAt.hasDerivAt.sub_const
      (Real.log 2:ℂ)).deriv,s]
  have va : ‖G a‖ ≤ 1 := by
    unfold G
    rw [w,zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by norm_num))]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  obtain ⟨j,l,u,r⟩ := shifted_level E G
  let z := (j:ℂ) * (2*π*Complex.I)
  have n : ‖z‖ = (j:ℝ)*(2*π) := by simp [z]
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast l
  have o : 1 ≤ ‖z‖ := by
    rw [n]
    exact one_le_mul_of_one_le_of_one_le j1 (by linarith only [Real.pi_gt_three])
  have f (x) (q : x ∈ ball a R) (k : ‖G x‖ = ‖z‖) (v : Complex.exp (G x) = 1) :
      False := by
    apply r
    have h₂ : Complex.exp (Real.log 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_exp,Real.exp_log (by norm_num),Complex.ofReal_ofNat]
    have u := h x q
    rw [show g x = G x + (Real.log 2:ℂ) from (sub_add_cancel ..).symm,
      Complex.exp_add,v,h₂,one_mul] at u
    exact Finset.mem_image.mpr ⟨x,m x q (by linear_combination -u),k.trans n⟩
  have ez : Complex.exp z = 1 := by simp [z]
  have ans := vertical an p o va
    (by unfold G; rw [map_sub,w,map_zero,Complex.conj_ofReal])
    (by unfold z; rw [map_mul,map_mul,map_mul,map_natCast,map_ofNat,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,mul_neg]) (by
    intro x q
    exact ⟨fun l ↦ f _ q (congrArg norm l) (l.symm ▸ ez),
      fun l ↦ f _ q (by rw [l,norm_neg]) (by rw [l,Complex.exp_neg,ez,inv_one])⟩)
  rw [da,norm_neg,n] at ans
  have l' : (j:ℝ) ≤ E.card+1 := by exact_mod_cast u
  linarith only [ans,mul_le_mul_of_nonneg_left l' Real.pi_pos.le]

public theorem opposite_moving {G : ℂ → ℂ} (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (u : AnalyticOnNhd ℂ G (ball a R))
    (nz : ∀ x ∈ ball a R, G x ≠ 0) (v : ∀ x ∈ ball a R, F x ≠ G x)
    (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = -G x → x ∈ E) :
    R*‖deriv F a‖ ≤ 50688*π*((E.card:ℝ)+1)*‖G a‖ := by
  let V := fun t ↦ F t / G t
  have h : AnalyticOnNhd ℂ V (ball a R) := fun x w ↦ (d x w).div (u x w) (nz x w)
  have k := opposite h p (by simp [V,e])
    (fun x w y ↦ v x w ((div_eq_one_iff_eq (nz x w)).mp y)) E
    (fun x w y ↦ m x w (by simpa using (div_eq_iff (nz x w)).mp y))
  have s := mem_ball_self (x:=a) p
  have t := nz a s
  have b : deriv V a = deriv F a / G a := by
    rw [show deriv V a = _ from (((d _ s).differentiableAt.hasDerivAt).div
      ((u _ s).differentiableAt.hasDerivAt) t).deriv,e,zero_mul,sub_zero]
    field_simp
  rwa [b,norm_div,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr t)] at k


/-- Two nonintersecting opposite graphs, with at most one point of
contact in total. No condition on the number of zeros of F is needed. -/
public theorem two_graphs {G : ℂ → ℂ} (d : AnalyticOnNhd ℂ F (ball a R)) (p : 0 < R)
    (e : F a = 0) (u : AnalyticOnNhd ℂ G (ball a R))
    (nz : ∀ x ∈ ball a R, G x ≠ 0)
    (E : Finset ℂ) (m : ∀ x ∈ ball a R, F x = G x ∨ F x = -G x → x ∈ E)
    (t : E.card ≤ 1) :
    R*‖deriv F a‖ ≤ 101376*π*‖G a‖ := by
  have j : (E.card:ℝ) ≤ 1 := by exact_mod_cast t
  have l : 50688*π*((E.card:ℝ)+1)*‖G a‖ ≤ 101376*π*‖G a‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left j Real.pi_pos.le]
  by_cases v : ∀ x ∈ ball a R, F x ≠ G x
  · exact (opposite_moving d p e u nz v E (fun x w h ↦ m x w (.inr h))).trans l
  push Not at v
  obtain ⟨x,y,s⟩ := v
  have u' : AnalyticOnNhd ℂ (fun z ↦ -G z) (ball a R) := fun z w ↦ (u z w).neg
  have w : ∀ z ∈ ball a R, F z ≠ -G z := by
    intro z q h
    have k := Finset.card_le_one.mp t x (m x y (.inl s)) z (m z q (.inr h))
    subst z
    exact nz x y (by linear_combination (h-s)/2)
  have b := opposite_moving d p e u' (fun z q ↦ neg_ne_zero.mpr (nz z q)) w E
    (fun z q r ↦ m z q (.inl (by simpa using r)))
  rw [norm_neg] at b
  exact b.trans l

end
end MandelbrotArea.Periods.Distortion
