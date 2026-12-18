module

public import MandelbrotArea.SurgeryProductLeapRecord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Transfer of an expanding copy to an isolated return
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ProductCopy

public lemma Burst.small (s : c ∉ attracting) (a : 0 < A) (b : 1 ≤ B)
    (w : Witness c n i j (16*A) C) (h : Burst c n j q B) (r : Replica c i j B) :
    Small c n i j A := by
  obtain ⟨z,e,k⟩ := h.rate
  have u := dist_pos.mpr (show z ≠ c by
    rintro rfl
    obtain ⟨m,_,d⟩ := e
    exact LocalSize.no_zero s m ((critical_eq _ _).trans d))
  obtain ⟨d,g⟩ := r.orbit s b
  constructor
  · intro y E
    linarith only [mul_le_mul_of_nonneg_left d a.le,w.2.2 y E,
      show 0 ≤ A*‖critical j c‖^2*‖dyn c i‖ by positivity]
  apply lt_of_mul_lt_mul_left _ u.le
  linarith only [mul_le_mul_of_nonneg_left g (mul_pos u a).le,
    mul_le_mul_of_nonneg_right k (mul_nonneg a.le (norm_nonneg (dyn c i))),w.2.2 z e]

public theorem transfer (s : c ∉ attracting) (b : 1 ≤ B) (t : 1 ≤ T)
    (y : ‖critical m c‖ ≤ K*‖critical j c‖)
    (d : ∀ k ≤ i, T*K*‖critical j c‖ < ‖critical k c‖)
    (r : Replica c i j (B*K^2)) (h : Burst c n m q B) :
    i < m ∧ (∀ k ≤ i, T*‖critical m c‖ < ‖critical k c‖) ∧ Replica c i m B := by
  have V (k) (u : k ≤ i) : T*‖critical m c‖ < ‖critical k c‖ := by
    apply lt_of_le_of_lt _ (d k u)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left y (zero_le_one.trans t)
  refine ⟨lt_of_not_ge (fun e ↦ (V m e).not_ge
    (le_mul_of_one_le_left (norm_nonneg _) t)),V,replica s b h.large ?_⟩
  apply r.domain.mono
  apply ball_subset_ball
  have v := pow_le_pow_left₀ (norm_nonneg _) y 2
  rw [mul_pow] at v
  linarith only [mul_le_mul_of_nonneg_left v (zero_le_one.trans b)]

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
