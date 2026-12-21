module

public import MandelbrotArea.RimReturnPlaneFlatWeighted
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
# Uniform comparison from a single isolated pair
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
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

/-- Along a sequence with the polar bound, every sufficiently close
isolated collision controls the weighted motion of the whole prefix. -/
public theorem control_all (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (h : 0 < σ) (Q : Polar.Law l c κ₀ B) :
    ∃ P ε : ℝ, 0 < P ∧ 0 < ε ∧ ∀ᶠ m in l, ∀ ⦃i j : ℕ⦄,
      Duo.Pair c (κ₀ m) i j T σ ε → velocity c i ≠ velocity c j ∧
        Bounds c (κ₀ m) (P*‖velocity c i - velocity c j‖) := by
  obtain ⟨A,y,W⟩ := FlightWindow.source b
  have U := one_pos.trans_le t
  have Y := one_pos.trans_le y
  obtain ⟨a,η,N,p,e,g,F⟩ := first_floor b t h
  obtain ⟨θ,z,D⟩ := floors b t h
  obtain ⟨M,w,H⟩ := Moment.circle b t (lt_min h p)
  obtain ⟨R,d₀,L⟩ := Q.bound M w
  have R₀ : 0 < R := by linarith only [d₀,w]
  let μ := θ/(8*A*T^3)
  have u : 0 < μ := by unfold μ; positivity
  obtain ⟨P,v,V⟩ := affine_bound u R₀.le (FlightResponse.slice_pos y
    (by linarith only [w,d₀] : 1 ≤ 2*R)).1 y
      (N*(4096*A/η*(T+1)*M)) (N*(price A (T+1) M η * A))
  let X := μ/(2*R*(40*π))
  have i₀ : 0 < X := by unfold X; positivity
  refine ⟨P,min (1/2) (X^2),v,by positivity,?_⟩
  filter_upwards [Q.shield,L] with m S Z
  intro i j J
  have Ω := W s S (norm_nonneg _)
  have I := J.first.le.trans J.last
  obtain ⟨d,d₁,d₂,G⟩ := H s S ((min_le_left _ _).trans J.separate.1) J.left
  obtain ⟨d₃,d₄⟩ := lt_min_iff.mp d₂
  have E := D s S J.first J.last J.separate J.left J.right J.close
  obtain ⟨B₀,B₁⟩ := F s S I J.left (fun n h ↦ J.separate.2 _ (h.trans J.first) h.ne)
  have f : R*(40*π*Real.sqrt (Moment.fraction c i j)) ≤ μ/2 := by
    have j₀ : Real.sqrt (Moment.fraction c i j) ≤ X :=
      Real.sqrt_le_iff.mpr ⟨i₀.le,J.small.trans (min_le_right ..)⟩
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*R*(40*π))).mp j₀]
  exact weighted Ω w d₀ Z t (J.relax (min_le_left ..)) d₁ d₃ (d₄.le.trans e) G u
    (charge_lower Ω I E.2 t J.left J.right) f g ((Finset.card_le_card
      (Duo.smaller d₄.le)).trans B₀) (fun _ x ↦ B₁ _ (Duo.smaller d₄.le x)) V

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
