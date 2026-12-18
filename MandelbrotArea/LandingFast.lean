module

public import MandelbrotArea.LandingBridge
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# The obstruction to finding small preimages with bounded derivatives
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

/-- Uniformly large derivatives only on preimages whose nonterminal
points stay at least one twelfth as far out as their starting point. -/
@[expose] public def Fast (c : ℂ) (r A : ℝ) :=
  ∀ n, 0 < n → ∀ z, ‖z‖ < 6*10^60*r →
    ¬ Slow c z n (24*10^60*A) 12

public lemma fast_of_failure (d : ¬ ∃ B, 0 < B ∧ Supply c B) (a : 0 < A) :
    ∃ r, 0 < r ∧ Fast c r A := by
  have h : ¬Supply c (24*10^60*A) := fun m ↦ d ⟨_,by positivity,m⟩
  unfold Supply at h
  push Not at h
  obtain ⟨δ,p,k⟩ := h
  refine ⟨δ/(6*10^60),by positivity,?_⟩
  intro n e z u
  exact k n e z (by rw [mul_div_cancel₀ _ (by norm_num : (6:ℝ)*10^60 ≠ 0)] at u;exact u)

public lemma Fast.jump (d : Fast c r A) (s : InfiniteReturns c)
    (h : Previous c k q (2*size c q)) (u : size c q < r) :
    A * ‖dyn c k‖ < ‖dyn c q‖ := by
  obtain ⟨_,z,b,w,g,t⟩ := h.bridge s
  have v : ‖z‖ < 6*10^60*r := by linarith only [b,u]
  by_contra! j
  have m := (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero k))).mpr j
  exact d _ (Nat.sub_pos_of_lt h.lt) z v ⟨w,g,t.trans (mul_le_mul_of_nonneg_left m (by positivity))⟩

public lemma first : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]

public lemma Fast.predecessor (d : Fast c r A) (s : InfiniteReturns c)
    (h : Previous c k q (2*size c q)) (u : size c q < r)
    (a : 1 ≤ A) (b : ‖dyn c q‖ ≤ A) :
    0 < k ∧ ‖dyn c k‖ < ‖dyn c q‖ := by
  have e := d.jump s h u
  constructor
  · by_contra! l
    rw [Nat.eq_zero_of_le_zero l,first] at e
    linarith
  exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) a) e

end Landing

end
end MandelbrotArea.Periods.Ramified
