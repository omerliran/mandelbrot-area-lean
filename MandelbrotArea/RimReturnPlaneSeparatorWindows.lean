module

public import MandelbrotArea.RimReturnPlaneSeparatorWindow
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
# Vanishing cumulative gains across arbitrarily many shorter periods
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

/-- Arbitrarily many shorter periods fit into a window with
vanishing relative gain. The scale factors and derivative floors
can depend on the number of periods but not on the desired gain. -/
public theorem windows (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (v : 0 < η) (N : ℕ) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ k : ℕ in atTop, Shielded c k B → η ≤ ‖dyn c (k+1)‖ →
        ∃ i m, Window c (N+1) k i m T θ ∧ proximity c i < (1+δ)*proximity c k := by
  induction N generalizing B η with
  | zero =>
    obtain ⟨T,e,t,p,H⟩ := cut s f b v
    refine ⟨T,e,t,p,?_⟩
    intro δ a
    filter_upwards [H δ a] with k h g y
    obtain ⟨i,m,Z,W⟩ := h g y
    exact ⟨i,m,Z.first,W⟩
  | succ N ih =>
    obtain ⟨T,e,t,p,H⟩ := cut s f b v
    obtain ⟨A,u,a,q,J⟩ := ih (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b) p
    refine ⟨A*T,min e u,one_le_mul_of_one_le_of_one_le a t,lt_min p q,?_⟩
    intro δ d
    let ε := Real.sqrt (1+δ)-1
    have P : 0 < ε := sub_pos.mpr (by
      have h := Real.sq_sqrt (show 0 ≤ 1+δ by positivity)
      nlinarith only [d,h,Real.sqrt_nonneg (1+δ)])
    have E : (1+ε)*(1+ε) = 1+δ := by
      unfold ε
      rw [add_sub_cancel,← sq,Real.sq_sqrt (by positivity)]
    obtain ⟨M,G⟩ := eventually_atTop.mp (J ε P)
    filter_upwards [H ε P,eventually_ge_atTop (2*M+1)] with k F U g y
    obtain ⟨l,j,Z,W⟩ := F g y
    have L : M ≤ l := by have := Z.time; have := Z.order; omega
    obtain ⟨i,m,X,D⟩ := G l L (Z.shield g) Z.strong
    refine ⟨i,min j m,Z.attach X a,?_⟩
    have K := D.trans (mul_lt_mul_of_pos_left W (by positivity : 0 < 1+ε))
    rwa [← mul_assoc,E] at K

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
