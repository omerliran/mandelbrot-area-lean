module

public import MandelbrotArea.SurgeryRemainder
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A derivative zero in the passage gives an earlier small return on the same tower
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public structure Earlier (q : ℕ) (U S : Set ℂ) (n : ℕ) (ε C B : ℝ)
    (V : ↑components) : Prop where
  retained : ∃ D, closure U ⊆ D ∧ Level (central V).val q S D
  divides : q ∣ period V
  period_le : period V ≤ n
  residue : q ∣ n%period V
  positive : 0 < n%period V
  short : 2*(n%period V) < n
  value : ‖point (central V).val 0 (n%period V)‖ < ε
  derivative : C^(n/period V) * ‖dyn (central V).val (n%period V)‖ ≤ B

public theorem earlier (a : Perturb.Fixed c q U S η) (k : Level c q U W)
    (e : y ∈ ball c η) (h : ∀ i < m, point y 0 (i*q) ∈ S)
    (v : point y 0 (m*q) ≠ 0) (j : ‖point y 0 (m*q)‖ < ε)
    (t : dyn y (m*q) = 0)
    (w : ∀ V : ↑components, (central V).val = y →
      C^((m*q)/period V) * ‖dyn (central V).val ((m*q)%period V)‖ ≤ B) :
    ∃ V : ↑components, (central V).val = y ∧ Earlier q U S (m*q) ε C B V := by
  obtain ⟨p,V,rfl,d,l⟩ := early_center a k.period h e t
  have z := at_remainder V (m*q)
  have r : q ∣ (m*q)%period V := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.mod_mod_of_dvd _ d,Nat.mod_eq_zero_of_dvd (dvd_mul_left _ _)])
  have b : 0 < (m*q)%period V := by
    apply Nat.pos_of_ne_zero
    intro h₀
    rw [h₀] at z
    exact v z.symm
  refine ⟨V,rfl,p,d,l,r,b,?_,by rwa [z],w _ rfl⟩
  have u := Nat.mod_lt (m*q) (period_pos V)
  have g := Nat.mul_le_mul_left (period V) (show 1 ≤ (m*q)/period V from
    Nat.div_pos l (period_pos V))
  have y := Nat.mod_add_div (m*q) (period V)
  omega

@[expose] public def deep (c : ℂ) (q : ℕ) (U S : Set ℂ) (m : ℕ)
    (L s ε C B : ℝ) (E : Set ℂ) :=
  retained c q S m L s ε E ∧
  ∀ x ∈ E, ∀ y ∈ closedBall x (s*(dist c x/L)), dyn y (m*q) = 0 →
    ∃ V : ↑components, (central V).val = y ∧ Earlier q U S (m*q) ε C B V

public theorem deep_tube (a : Perturb.Fixed c q U S η) (k : Level c q U W)
    (u : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) (l : 0 < L)
    (d : 0 ≤ s) (t : s < 1) (e : 0 < ε) (p : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {r m E}, 0 < m → r ≤ δ → ‖point c 0 (m*q)‖ < δ →
      Passage c q S m (room c r (m*q) B) L E → deep c q U S m L s ε C B E := by
  obtain ⟨δ,y,g⟩ := full_tube a k u f b l d t e
  obtain ⟨σ,w,j⟩ := remainder_near f u.exceptional_mem.2
    (show 0 < (L+1)/(1-s) from div_pos (by positivity) (sub_pos.mpr t)) p
  refine ⟨min δ (min σ η),lt_min y (lt_min w a.positive),fun {r m E} m₀ r₀ h P ↦ ?_⟩
  obtain ⟨u₁,u₂⟩ := le_min_iff.mp (r₀.trans (min_le_right _ _))
  have H := g m₀ (r₀.trans (min_le_left _ _)) (h.trans_le (min_le_left _ _)) P
  refine ⟨H,fun x v y m₁ t₀ ↦ ?_⟩
  obtain ⟨i,k₀,h₀⟩ := H _ v _ m₁
  have v₀ : y ∈ ball c r := by
    rcases dist_nonneg (x:=c) (y:=x) |>.eq_or_lt with z|z
    · rw [← z,zero_div,mul_zero,closedBall_zero,mem_singleton_iff] at m₁
      exact m₁.symm ▸ (P.parameters v).1
    exact (P.width x v (closedBall_subset_ball
      (mul_lt_of_lt_one_left (div_pos z l) t) m₁)).1
  refine earlier a k (ball_subset_ball u₂ v₀) h₀ i k₀ t₀ ?_
  rintro V rfl
  apply j (ball_subset_closedBall (ball_subset_ball u₁ v₀))
  intro z t₁
  exact (show ‖dyn z (m*q)‖ < B from (P.width x v (relative_inclusion l t m₁ t₁)).2).le

end Terminal

end
end MandelbrotArea.Periods.Surgery
