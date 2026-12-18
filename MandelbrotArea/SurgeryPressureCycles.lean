module

public import MandelbrotArea.SurgeryPressureChord
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Uniform estimates on complete cycle derivatives at variable displacements
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


public lemma large (p : offset H ≤ t) : 10^11 ≤ t * jac H := by
  rw [offset] at p
  linarith only [(Edge.scales H).1,mul_le_mul_of_nonneg_right p (jac_pos H).le]

public lemma depth (p : Parabola.Profile H z t) :
    1 ≤ 10^4*(t*jac H)*Tangent.depth H (Cone.along H z t) := by
  have y := mul_le_mul_of_nonneg_right p.depth (jac_pos H).le
  linarith only [y,(Edge.scales H).1]

public theorem cycles (a : offset H ≤ t) (p : Parabola.Profile H z t) (n : ℕ) :
    ‖dyn (Cone.along H z t) (complete n H)‖ ≤ (t*jac H)^4 := by
  have y := p.retained 1 one_pos le_rfl
  rw [one_pow,mul_one] at y
  obtain ⟨h,e⟩ := Tangent.inside (y (mem_ball_self (by linarith only [p.pos])))
  have l := Flow.cycles H h (n/period H)
  rw [e,show n / period H * period H = complete n H from rfl] at l
  have k := depth p
  rw [Tangent.depth] at k
  have b := pow_le_one₀ (by linarith only [norm_nonneg (Tangent.mark H (Cone.along H z t))] :
      0 ≤ 1-(1-‖Tangent.mark H (Cone.along H z t)‖)/2)
    (by linarith only [h]) (n:=n/period H)
  have g := sq_nonneg (t*jac H)
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (large a) 2) g
  linarith only [j,g,mul_le_mul_of_nonneg_left l g,mul_le_mul_of_nonneg_left b g,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one k 2)
      (norm_nonneg (dyn (Cone.along H z t) (complete n H)))]

end Pressure

end
end MandelbrotArea.Periods.Surgery
