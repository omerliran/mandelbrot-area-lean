module

public import MandelbrotArea.RimReturnPlaneExchangeVelocity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Transfer costs for an earlier endpoint at a comparable scale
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
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

/-- The earlier endpoint need only be comparable in size and have a
positive lower bound on its own derivative. -/
public lemma cost (Ω : Source c k r ρ A B δ) (p : 0 < μ) (t : 1 ≤ T)
    (q : ‖Moment.point c k j‖ ≤ T) (w : 0 < η) (v : η ≤ ‖dyn c (j+1)‖) :
    FlightCut.cost c j (μ*r) ≤ FlightCut.cap (μ/T) η := by
  have i := one_pos.trans_le t
  have g := Ω.pos
  have h := norm_pos_iff.mpr (Ω.returns.no_center j)
  have l := norm_pos_iff.mpr (Ω.returns.nonzero j)
  rw [Moment.point,norm_div,Ω.final,div_le_iff₀ g] at q
  rw [Rescaling.critical_step] at v
  unfold FlightCut.cost FlightCut.cap
  apply add_le_add
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    field_simp
    linarith only [q]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.log_le_log (by positivity)
  have R : ‖critical j c‖ * η ≤ 2*(T*r)^2*‖dyn c j‖ := by
    linarith only [mul_le_mul_of_nonneg_left v h.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.le q 2) l.le]
  field_simp
  linarith only [R]

@[expose] public def before (c : ℂ) (k i j n : ℕ) (a : ℂ) (b : ℕ → ℂ) (z : ℂ) :=
  Moment.part c k i z - Moment.part c k j z - a*Moment.corrected c k (form c n b) (rate c n) z

public lemma cost_before (Ω : Source c k r ρ A B δ)
    (l : i ≤ k) (y : j ≤ k) (e : n ≤ k) (g : Chain c n β₀)
    (t : 1 ≤ T) (q : ‖Moment.point c k n‖ ≤ T) (w : 0 < η) (h : η ≤ ‖dyn c (n+1)‖)
    (m : 1 ≤ R) (J : Moment.fraction c i j ≤ 1/2) (v : velocity c i - velocity c j = a*rate c n) :
    ∃ F, Budget c 0 F (40*π*Real.sqrt (Moment.fraction c i j)+
      ‖a‖*max 1 (FlightCut.cap (FlightResponse.slice A R/T) η)) ∧
      ∀ z, TestedOn c k R z → zoom (critical k c) F z = before c k i j n a β₀ z := by
  obtain ⟨p,y₀⟩ := FlightResponse.slice_pos Ω.norm m
  have u := (FlightResponse.allowance Ω.norm m p y₀).1
  have b := norm_pos_iff.mpr (Ω.returns.no_center i)
  have L : ‖critical i c-critical j c‖ ≤ ‖critical i c‖/2 := by
    linarith only [(div_le_iff₀ b).mp J]
  obtain ⟨β₁,H⟩ := QuadTransfer.construct (Ω.returns.nonzero (k+1))
  have D := (FlightDelta.budget H l y L).subtract (FlightCut.earlier Ω p u e g) a
  rw [v,sub_self] at D
  have Z : 0 ≤ Moment.fraction c i j := by unfold Moment.fraction; positivity
  have U := FlightDelta.root Z (J.trans (by norm_num))
  refine ⟨_,D.increase (add_le_add U (mul_le_mul_of_nonneg_left
    ((cost Ω p t q w h).trans (le_max_right _ _)) (norm_nonneg _))),?_⟩
  intro z m₀
  simp only [before,Moment.part,Moment.corrected,zoom]
  rw [FlightResponse.adjusted_eq Ω m p y₀ m₀ e β₀]
  simp only [div_eq_mul_inv]
  linear_combination -(critical k c*z⁻¹)*v

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
