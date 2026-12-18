module

public import MandelbrotArea.LandingPower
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
# Return times must grow faster than every power in the second case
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

public theorem rate (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (K B : ℝ) (p : ℕ) : ∀ᶠ q : ℕ in atTop, ‖dyn c q‖ ≤ K →
      B < ((q:ℝ)+1) * size c q^p := by
  obtain ⟨C,w,h⟩ := power s d K (p*6)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (B^6*K/C))]
    with q a y b
  have m := size_pos s a
  have u : 1 ≤ ((q:ℝ)+1) := by simp
  by_contra! j
  have v : B^6*K < (q:ℝ)*C := (div_lt_iff₀ w).mp y
  have t := h q a b
  have e : (q:ℝ) ≤ ((q:ℝ)+1)^3 :=
    le_trans (by linarith : (q:ℝ) ≤ (q:ℝ)+1) (le_self_pow₀ u (by decide))
  refine (v.trans_le ?_).not_ge
    (mul_le_mul (pow_le_pow_left₀ (by positivity) j 6) b (norm_nonneg _) (by positivity))
  calc
    (q:ℝ)*C ≤ ((q:ℝ)+1)^3 * (((q:ℝ)+1)^3 * size c q^(p*6) * ‖dyn c q‖) :=
      mul_le_mul e t w.le (by positivity)
    _ = (((q:ℝ)+1) * size c q^p)^6 * ‖dyn c q‖ := by rw [pow_mul];ring

public theorem of_rate (s : InfiniteReturns c) (p : ℕ) (K B : ℝ)
    (h : ∃ᶠ q : ℕ in atTop, ‖dyn c q‖ ≤ K ∧ ((q:ℝ)+1) * size c q^p ≤ B) :
    ∃ A, 0 < A ∧ Supply c A := by
  by_contra d
  obtain ⟨q,⟨a,b⟩,m⟩ := (h.and_eventually (rate s d K B p)).exists
  exact (m a).not_ge b

end Landing

end
end MandelbrotArea.Periods.Ramified
