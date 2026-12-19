module

public import MandelbrotArea.RimReturnPlaneExchangePrefix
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
# Tracking the rate at any earlier comparable visit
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

variable {S₀ : ℝ → ℕ → Prop}

public theorem prefix_estimate_via (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (A : ℝ) (t : 1 ≤ T) (w : 0 < η) (m : 1 ≤ M)
    (q : Access c M S₀) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {k i j n : ℕ} {a : ℂ} {β₀ : ℕ → ℂ} {x y δ : ℝ}, ‖critical k c‖ < r →
      Source c k x y A B δ → S₀ r k → i ≤ k → j ≤ k → n ≤ k → Chain c n β₀ →
      ‖Moment.point c k n‖ ≤ T → η ≤ ‖dyn c (n+1)‖ →
      Moment.fraction c i j ≤ 1/2 → velocity c i - velocity c j = a*rate c n →
      ∀ z, TestedOn c k M z →
      ‖before c k i j n a β₀ z‖ ≤ C*(Real.sqrt (Moment.fraction c i j)+‖a‖) := by
  obtain ⟨r,R,p,d,D⟩ := Exchange.estimate_eq_via s v b m q
  let U := max 1 (FlightCut.cap (FlightResponse.slice A R/T) η)
  have e : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  have L := m.trans d
  have i := one_pos.trans_le L
  refine ⟨r,R*(40*π+U),p,by positivity,?_⟩
  intro k i j n a β₀ x y δ h Ω Q₀ i₀ j₀ n₀ g N S J W z Z
  obtain ⟨F,f,H⟩ := cost_before Ω i₀ j₀ n₀ g t N w S L J W
  have Q : 0 ≤ 40*π*Real.sqrt (Moment.fraction c i j)+‖a‖*U := by positivity
  have Y : AnalyticOnNhd ℂ (before c k i j n a β₀) (patch c k R) := by
    intro l u
    exact (((Moment.simple Ω i₀ 0).sub (Moment.simple Ω j₀ 0)).sub
      ((Moment.double Ω n₀ g 0).scalar a)).analytic _ L _ (Moment.window_iff.mp u)
  apply (D h Ω.shield Q₀ f Q Y H Z).trans
  rw [mul_assoc R]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  change 40*π*Real.sqrt (Moment.fraction c i j)+‖a‖*U ≤ _
  linarith only [show 0 ≤ U*Real.sqrt (Moment.fraction c i j) by positivity,
    show 0 ≤ π*‖a‖ by positivity]

public theorem prefix_estimate (s : InfiniteReturns c) (v : ¬Ample c) (b : 1 ≤ B)
    (A : ℝ) (t : 1 ≤ T) (w : 0 < η) (m : 1 ≤ M)
    (q : ∀ t, 0 < t → t ≤ 1 → 0 < Γ t) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
    ∀ {k i j n : ℕ} {a : ℂ} {β₀ : ℕ → ℂ} {x y δ : ℝ}, ‖critical k c‖ < r →
      Source c k x y A B δ → Rings c k M Γ → i ≤ k → j ≤ k → n ≤ k → Chain c n β₀ →
      ‖Moment.point c k n‖ ≤ T → η ≤ ‖dyn c (n+1)‖ →
      Moment.fraction c i j ≤ 1/2 → velocity c i - velocity c j = a*rate c n →
      ∀ z, TestedOn c k M z →
      ‖before c k i j n a β₀ z‖ ≤ C*(Real.sqrt (Moment.fraction c i j)+‖a‖) := by
  exact prefix_estimate_via s v b A t w m (via_rings (M:=M) q).access

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
