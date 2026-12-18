module

public import MandelbrotArea.RadialFilter
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Isolation of a single coefficient on a boundary neighborhood

Filtering a finite block changes the analytic bound by the product
of the separation costs. The remainder retains its order of
vanishing.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Fabry
noncomputable section

variable {ξ z a : ℂ} {s : Finset ℕ} {ε δ r h B M R : ℝ} {n j C : ℕ}
variable {f : ℂ → ℂ} {b : ℕ → ℂ} {L : ℕ} {u : ℝ}

public structure Approx (f : ℂ → ℂ) (ξ : ℂ) (r M : ℝ) (L : ℕ)
    (b : ℕ → ℂ) (n : ℕ) (s : Finset ℕ) : Prop where
  nonneg : 0 ≤ M
  analytic : AnalyticOnNhd ℂ f (ball ξ r)
  full : ∀ z ∈ ball ξ r, ‖f z‖ ≤ M
  tail : ∀ z ∈ ball ξ r, ‖z‖ < 1 → ‖f z - block b n s z‖ ≤ M * ‖z‖^L

public theorem Approx.remove (w : ‖ξ‖ = 1) (p : 0 < u) (y : u < 1)
    (g : j ∉ s) (h : Approx f ξ (r+(1-u)) M L b n (insert j s)) :
    Approx (cut u n j f) ξ r (toll u n j * M) L (adjust u n j b) n s := by
  have t := h.nonneg
  constructor
  · unfold toll; positivity
  · intro z hz
    obtain ⟨d,e⟩ := contract w p.le y.le hz
    have m : AnalyticAt ℂ (fun v : ℂ ↦ (u:ℂ)*v) z :=
      analyticAt_const.mul analyticAt_id
    exact (((h.analytic _ e).comp m).sub
      (analyticAt_const.mul (h.analytic z d))).div_const
  · intro z hz
    obtain ⟨d,e⟩ := contract w p.le y.le hz
    exact cut_bound p.le y.le (h.full _ d) (h.full _ e)
  · intro z hz q
    obtain ⟨d,e⟩ := contract w p.le y.le hz
    have l : ‖(u:ℂ)*z‖ ≤ ‖z‖ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
      exact mul_le_of_le_one_left (norm_nonneg _) y.le
    rw [← cut_block u n g,← cut_sub,mul_assoc]
    exact cut_bound p.le y.le (h.tail z d q)
      ((h.tail _ e (l.trans_lt q)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l L) t))

public theorem isolate (w : ‖ξ‖ = 1) (p : 0 < u) (y : u < 1) (e : n ∉ s)
    (h : Approx f ξ (r+s.card*(1-u)) M L b n s) :
    ∃ g : ℂ → ℂ, ∃ c : ℕ → ℂ, c n = b n ∧
      Approx g ξ r ((∏ j ∈ s, toll u n j)*M) L c n ∅ := by
  induction s using Finset.induction_on generalizing b f M with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at h
    rw [Finset.prod_empty,one_mul]
    exact ⟨f,b,rfl,h⟩
  | @insert j s g ih =>
    simp only [Finset.mem_insert,not_or] at e
    rw [Finset.card_insert_of_notMem g,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      ← add_assoc] at h
    obtain ⟨G,c,d,t⟩ := ih e.2 (h.remove w p y g)
    refine ⟨G,c,d.trans (keep p y (Ne.symm e.1) _),?_⟩
    rw [Finset.prod_insert g,mul_comm (toll u n j),mul_assoc]
    exact t

end
end MandelbrotArea.Fabry
