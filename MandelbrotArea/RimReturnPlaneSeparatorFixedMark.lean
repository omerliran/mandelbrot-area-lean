module

public import MandelbrotArea.RimReturnPlaneSeparatorSelected
public import MandelbrotArea.RimReturnPlaneSeparatorMatchedPasses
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
# One threshold for a fixed bound on the reciprocal radius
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

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

public theorem fixed_repeated (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (o : 0 < α) (d : α ≤ 1) {A : ℕ} (a : 0 < A)
    (p : 0 < β) (q : β < 1) (u : 0 < ε) (N m : ℕ) (κ₁ : ℝ) :
    ∃ n : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ k ≥ n, ∀ i y, 0 < m →
      Selected c k i A m y B T α κ₁ → NearWeak c k i θ →
      Sweep.NearlyNeutral.Match c k n (α*‖critical k c‖) κ₁ 1 θ i y →
      Repeated c k i y.1 N β ε θ := by
  by_contra! h
  let r := fun n : ℕ ↦ 1/((n:ℝ)+1)
  have r₀ (n : ℕ) : 0 < r n := by unfold r;positivity
  choose K R I Y H using fun n ↦ h n _ (r₀ n)
  have V : Matching atTop c K I Y B T α κ₁ m := by
    refine ⟨s,b,t,o,d,(H 0).1,tendsto_atTop_mono R tendsto_id,?_,?_⟩
    · filter_upwards with v
      have X := (H v).2.1
      exact ⟨X.shield,X.base,X.time,X.size,X.mark⟩
    intro δ δ₀ j
    have X : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [X.eventually (gt_mem_nhds δ₀),eventually_ge_atTop j] with v J E
    obtain ⟨_,_,F,G,_⟩ := H v
    exact ⟨F.mono (le_of_lt J),loosen G E (le_of_lt J)⟩
  have W := V.available a (Eventually.of_forall (fun v ↦ (H v).2.1.place))
  obtain ⟨γ,γ₀,B₁⟩ := V.repeated W p q
  have X : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨v,g,h₀⟩ := ((B₁ u N).and (X.eventually (gt_mem_nhds γ₀))).exists
  exact (H v).2.2.2.2 (g.reduce (le_of_lt h₀))

public theorem fixed_near (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (o : 0 < α) (d : α ≤ 1) {A : ℕ} (a : 0 < A)
    (p : 0 < β) (q : β < 1) (u : 0 < ε) (N m : ℕ) (κ₁ : ℝ) :
    ∃ n : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ k ≥ n, ∀ i y, 0 < m →
      Selected c k i A m y B T α κ₁ → NearWeak c k i θ →
      Sweep.NearlyNeutral.Match c k n (α*‖critical k c‖) κ₁ 1 θ i y →
      Quiet c k i y.1 N β ε := by
  obtain ⟨n,θ,h,F⟩ := fixed_repeated s b t o d a p q u N m κ₁
  exact ⟨n,θ,h,fun k K i y R V W U ↦ (F k K i y R V W U).toQuiet⟩

public theorem fixed_mark (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (o : 0 < α) (d : α ≤ 1) {A : ℕ} (a : 0 < A)
    (p : 0 < β) (q : β < 1) (u : 0 < ε) (N m : ℕ) (κ₁ : ℝ) :
    ∃ n : ℕ, ∃ θ : ℝ, 0 < θ ∧ ∀ k ≥ n, ∀ i y, 0 < m →
      Selected c k i A m y B T α κ₁ → ‖dyn c (i+1)‖ ≤ θ →
      Sweep.NearlyNeutral.Match c k n (α*‖critical k c‖) κ₁ 1 θ i y →
      Quiet c k i y.1 N β ε := by
  obtain ⟨n,θ,h,F⟩ := fixed_near s b t o d a p q u N m κ₁
  exact ⟨n,θ,h,fun k K i y R V W U ↦ F k K i y R V (NearWeak.self V.time W) U⟩

end WeakReturn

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
