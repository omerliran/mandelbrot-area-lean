module

public import MandelbrotArea.RimReturnChartMass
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
# Mass in normalized disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}

public lemma dilate (p : u ≠ 0) (m : z ∈ ball (u*x) (‖u‖*r)) :
    z/u ∈ ball x r := by
  rw [mem_ball,dist_eq_norm,div_sub' p,norm_div,div_lt_iff₀ (norm_pos_iff.mpr p),mul_comm r]
  simpa only [mem_ball,dist_eq_norm] using m

public lemma weight (p : u ≠ 0) (x : ℂ) (d : 0 < r) (A : ℝ) :
    (∫ _z in ball (u*x) (‖u‖*r), A/‖u‖^2) = r^2*π*A := by
  have v := norm_pos_iff.mpr p
  rw [setIntegral_const,smul_eq_mul,measureReal_def,Complex.volume_ball,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal]
  change (‖u‖*r)^2*π*(A/‖u‖^2) = _
  field_simp

public lemma lower (p : u ≠ 0) (d : 0 < r)
    (j : IntegrableOn F (ball (u*x) (‖u‖*r)))
    (h : ∀ z ∈ ball x r, A ≤ ‖zoom u F z‖) :
    r^2*π*A ≤ ∫ z in ball (u*x) (‖u‖*r), ‖F z‖ := by
  rw [← weight p x d]
  refine setIntegral_mono_on (integrableOn_const measure_ball_ne_top) j.norm measurableSet_ball ?_
  intro z l
  have m := h _ (dilate p l)
  rwa [zoom,mul_div_cancel₀ _ p,norm_mul,norm_pow,← div_le_iff₀'
    (sq_pos_of_pos (norm_pos_iff.mpr p))] at m

public lemma upper (p : u ≠ 0) (d : 0 < r)
    (j : IntegrableOn F (ball (u*x) (‖u‖*r)))
    (h : ∀ z ∈ ball x r, ‖zoom u F z‖ ≤ A) :
    (∫ z in ball (u*x) (‖u‖*r), ‖F z‖) ≤ r^2*π*A := by
  rw [← weight p x d]
  refine setIntegral_mono_on j.norm (integrableOn_const measure_ball_ne_top) measurableSet_ball ?_
  intro z l
  have m := h _ (dilate p l)
  rwa [zoom,mul_div_cancel₀ _ p,norm_mul,norm_pow,← le_div_iff₀'
    (sq_pos_of_pos (norm_pos_iff.mpr p))] at m

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
