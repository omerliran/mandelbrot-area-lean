module

public import MandelbrotArea.SurgeryFlightResponseDenominator
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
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
# Exact Taylor truncation at an arbitrary early critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}
variable {a₀ a₁ : ℂ}
open FlightWindow

@[expose] public def cost (A R : ℝ) (N : ℕ) :=
  R^(N+1)*((N+2:ℝ)*(1+R^2)+A*R*(1+R^2)^2)*(4096*A)

public lemma cost_pos (a : 0 < A) (w : 0 < R) (N : ℕ) :
    0 < cost A R N := by unfold cost; positivity

public lemma ratio (Ω : Source c k r ρ A B δ) (l : j ≤ k) :
    ‖critical k c/critical j c‖ ≤ A := by
  rw [norm_div,Ω.final,div_le_iff₀ (norm_pos_iff.mpr (Ω.returns.no_center j))]
  exact Ω.earlier _ l

public lemma atom (Ω : Source c k r ρ A B δ) (l : j ≤ k)
    (w : 1 ≤ R) (t : TestedOn c k R z)
    (p : ‖a₀‖ ≤ 4096*A/‖dyn c (j+1)‖)
    (q : ‖a₁‖ ≤ 4096*A/‖dyn c (j+1)‖) (N : ℕ) :
    ‖kernel a₀ a₁ (critical k c*z/critical j c) -
      poly (N:=N) (fun m ↦ (a₀+(m.val:ℂ)*a₁)*(critical k c/critical j c)^m.val) z‖ ≤
      cost A R N * High.atom c k j (N+1) := by
  obtain ⟨u,y⟩ := denominator (Ω.returns.no_center k) (Ω.returns.no_center j) w t.2.1 (t.2.2 j l)
  have f : ‖critical k c*z/critical j c‖ ≤ A*R := by
    rw [← div_mul_eq_mul_div,norm_mul]
    exact mul_le_mul (ratio Ω l) t.2.1 (norm_nonneg _) (zero_le_one.trans Ω.norm)
  rw [polynomial _ _ _ _ _ u,norm_mul,norm_pow]
  have r₀ := one_pos.trans_le w
  have s := kernel_bound u y f r₀.le (zero_le_one.trans Ω.norm) p q N
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (show
    ‖critical k c*z/critical j c‖ ≤ ‖critical k c‖/‖critical j c‖*R by
      rw [← div_mul_eq_mul_div,norm_mul,norm_div]
      exact mul_le_mul_of_nonneg_left t.2.1 (by positivity)) _) s (norm_nonneg _) (by positivity)).trans ?_
  unfold High.atom cost
  exact le_of_eq (by rw [mul_pow]; ring)

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
