module

public import MandelbrotArea.SurgeryFlightResponseMatrix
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
# Spatial derivative and curvature estimates on a shielded source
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
variable {g₀ g₁ : ℕ → ℂ}

variable (Ω : Source c k r ρ A B δ)
include Ω

public lemma factor (l : i ≤ k) :
    ‖critical k c‖^2 * ‖Ratio.factor c i‖ ≤ 4*A := by
  rw [Ratio.factor,norm_div,Ω.final,← mul_div_assoc,
    div_le_iff₀ (norm_pos_iff.mpr (Ω.returns.no_center i)),← Ω.scale]
  linarith only [mul_le_mul_of_nonneg_left (Ω.clear.slope l) (zero_le_one.trans Ω.norm)]

public lemma curvature (l : i ≤ k) :
    ‖critical k c‖^2 * ‖bend c i‖ ≤ 384*A := by
  have a : AnalyticOnNhd ℂ ((quad c)^[i]) (ball c (ρ/128)) :=
    (iterate_entire c i).mono (subset_univ _)
  have m : MapsTo (deriv ((quad c)^[i])) (ball c (ρ/128))
      (closedBall (deriv ((quad c)^[i]) c) (3*‖dyn c i‖)) := by
    intro z p
    rw [mem_closedBall,dist_eq_norm,(state c c i).2.deriv]
    apply (norm_sub_le _ _).trans
    change _ + ‖dyn c i‖ ≤ _
    linarith only [(Ω.deriv l p).1]
  have p : 0 < ρ/128 := by have := Ω.clear.pos; positivity
  have w := Complex.norm_deriv_le_div_of_mapsTo_ball a.deriv.differentiableOn m p
  rw [QuadTransfer.second (Ω.returns.nonzero _),norm_mul,le_div_iff₀ p] at w
  have o := norm_pos_iff.mpr (Ω.returns.nonzero i)
  rw [Ω.final,← Ω.scale]
  apply le_of_mul_le_mul_right _ o
  linarith only [mul_le_mul_of_nonneg_left w (zero_le_one.trans Ω.norm)]

public lemma residue (l : i ≤ k) (v : Chain c i b₁) (q : j ≤ i) :
    ‖critical k c‖^2 * ‖dyn c j‖ * ‖b₁ j‖ ≤ 772*A := by
  have e : dyn c j * b₁ j = Ratio.factor c i + bend c i - bend c j := by
    rw [Ratio.factor,← v.first,← v.partial_sum q,add_sub_cancel_right]
  rw [mul_assoc,← norm_mul,e]
  have a := (norm_sub_le (Ratio.factor c i+bend c i) (bend c j)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  linarith only [factor Ω l,curvature Ω (q.trans l),curvature Ω l,
    mul_le_mul_of_nonneg_left a (sq_nonneg (‖critical k c‖))]

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
