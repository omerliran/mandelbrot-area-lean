module

public import MandelbrotArea.RimReturnShapeEntry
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
# Expansion for first entrances into a prescribed shape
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

public lemma Shape.slope (k : Chart c R m f g) (u : r < 1)
    (w : ‖v‖ ≤ r) (o : 0 < R) (q : R ≤ ‖f v‖) :
    (1-r)^4 * R ≤ 4 * ‖mulAt c (g v) m‖ * ‖deriv g 0‖ := by
  have b := w.trans_lt u
  have z := k.slope (mem_ball_zero_iff.mpr b)
  obtain ⟨A,_⟩ := Univalent.reverse_growth k.target.ana k.target.inj b
  rw [k.base,zero_sub,norm_neg,← z] at A
  have H := (mul_le_mul (sub_le_sub_left w 1) q o.le (sub_nonneg.mpr b.le)).trans A
  have x := (le_div_iff₀ (pow_pos (sub_pos.mpr b) 3)).mp
    (Univalent.derivative_upper k.source.ana k.source.inj b)
  have y : ‖deriv g v‖ * (1-r)^3 ≤ ‖deriv g 0‖ * 2 :=
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr u.le)
      (by linarith only [w]) 3) (norm_nonneg (deriv g v))).trans x).trans
      (mul_le_mul_of_nonneg_left (by linarith only [b]) (norm_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left y (norm_nonneg (mulAt c (g v) m)),
    mul_le_mul_of_nonneg_left H (pow_nonneg (sub_nonneg.mpr u.le) 3)]

public theorem Missing.shape_factor (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < α) (q : α < 1) (u : r < 1) (b : 0 < η) (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R m F f x v}, 0 < R → R < δ → Chart c R 0 F F →
      Chart c R 0 f f → f '' disk ⊆ F '' ball 0 α → ‖v‖ ≤ r →
      (quad c)^[m] x = f v → (∀ j < m, 2*R ≤ ‖(quad c)^[j] x‖) →
      (∀ j < m, ∀ z ∈ disk, η*R ≤ dist ((quad c)^[j] x) (F z)) →
      dist x c ≤ (C*R)^2 → R ≤ ‖f v‖ → K ≤ R * ‖mulAt c x m‖ := by
  have t := sub_pos.mpr u
  obtain ⟨δ,d,h⟩ := a.shape_entry s p q u b
  obtain ⟨ε,e,W⟩ := a.shape_close s u C (show 0 < (1-r)^4 / (4*K) by positivity)
  refine ⟨min δ ε,lt_min d e,?_⟩
  intro R m F f x v o j l y z w E g b₀ d₀ k₀
  obtain ⟨G,H,J,M⟩ := h o (lt_min_iff.mp j).1 l y z w E g b₀
  have X := W o (lt_min_iff.mp j).2 H (fun i b ↦ (M i b).1) w
    (by rw [J];exact d₀)
  have N := Shape.slope H u w o k₀
  rw [J] at N
  have Y := N.trans (mul_le_mul_of_nonneg_left X (by positivity))
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)] at Y
  apply le_of_mul_le_mul_left _ (show 0 < (1-r)^4 * (4*R) by positivity)
  linarith only [Y]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
