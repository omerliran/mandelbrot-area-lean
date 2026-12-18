module

public import MandelbrotArea.RimReturnGapReturn
import Ray.Analytic.Log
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
# Admission of each radial interval by a square-root derivative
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

public lemma small_gap (r : 0 < R) (k : 0 < K) (q : 0 ≤ h)
    (v : h ≤ R/(132*price*K^2)) (u : h ≤ 132*price*R*(R*D)) (p : 0 ≤ D) :
    K*h ≤ R*Real.sqrt (R*D) := by
  have c := price_pos
  have t := (le_div_iff₀ (by positivity : 0 < 132*price*K^2)).mp v
  have a := mul_le_mul t u q r.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 132*price by positivity)
  linarith only [a]

public lemma large_gap (s : InfiniteReturns c) (a : Missing c) (k : 0 < K)
    (e : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R d i x}, 0 < R → R < δ → R ≤ d → d ≤ 2*R →
      dist x c ≤ R^2 → ‖(quad c)^[i] x‖ + η*R ≤ d →
      (∀ j < i, d ≤ ‖(quad c)^[j] x‖) →
      2*K ≤ Real.sqrt (R*‖mulAt c x i‖) := by
  let B := 1+η/2
  have b : 1 < B := by unfold B; linarith only [e]
  have p := zero_lt_one.trans b
  obtain ⟨δ,z,f⟩ := a.factor s b B (show 0 < 8*K^2 by positivity)
  refine ⟨δ/2,by positivity,?_⟩
  intro R d i x r u q g h y l
  have v : 0 < d := r.trans_le q
  have m : d/B ≤ d := (div_le_self v.le b.le)
  have n : ‖(quad c)^[i] x‖ ≤ d/B := by
    rw [le_div_iff₀ p]
    unfold B
    have T := mul_le_mul_of_nonneg_left
      (show ‖(quad c)^[i] x‖ ≤ 2*R by linarith only [y,g,mul_pos e r]) e.le
    linarith only [T,y]
  have E := f (div_pos v p) (m.trans_lt (by linarith only [u,g])) n
    (fun j v ↦ by rw [mul_div_cancel₀ _ p.ne'];exact l j v)
    (by rw [mul_div_cancel₀ _ p.ne']; exact h.trans (pow_le_pow_left₀ r.le q 2))
  apply Real.le_sqrt_of_sq_le
  linarith only [E,mul_le_mul_of_nonneg_right (m.trans g) (norm_nonneg (mulAt c x i))]

/-- At any first visit, including one through an arbitrarily thin
outer band, the radial gain divided by the square root of the
scaled derivative tends uniformly to zero under Missing. -/
public theorem gain (s : InfiniteReturns c) (a : Missing c) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R d i x}, 0 < R → R < δ → R ≤ d → d ≤ 2*R →
      dist x c ≤ R^2 → ‖(quad c)^[i] x‖ < d →
      (∀ j < i, d ≤ ‖(quad c)^[j] x‖) →
      K*(d-‖(quad c)^[i] x‖) ≤ R*Real.sqrt (R*‖mulAt c x i‖) := by
  have c₀ := price_pos
  let η := 1/(132*price*K^2)
  have e : 0 < η := by unfold η; positivity
  obtain ⟨δ,z,f⟩ := large_gap s a k e
  refine ⟨δ,z,?_⟩
  intro R d i x r u q g h y l
  by_cases t : ‖(quad c)^[i] x‖ + η*R ≤ d
  · have E := f r u q g h t l
    linarith only [mul_le_mul_of_nonneg_left E r.le,mul_le_mul_of_nonneg_left g k.le,
      mul_nonneg k.le (norm_nonneg ((quad c)^[i] x))]
  have v : 0 < d := r.trans_le q
  have p := sub_pos.mpr y
  have J := derivative (no_short s (i+1)) p v (by linarith only [v]) rfl
    (radial _ l)
  apply small_gap r k p.le _ _ (norm_nonneg _)
  · rw [show R/(132*price*K^2) = η*R by unfold η;ring]
    linarith only [not_le.mp t]
  have H := pow_le_pow_left₀ v.le g 2
  linarith only [J,mul_le_mul_of_nonneg_left H
    (mul_nonneg c₀.le (norm_nonneg (mulAt c x i))),mul_le_mul_of_nonneg_left h
    (mul_nonneg c₀.le (norm_nonneg (mulAt c x i)))]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
