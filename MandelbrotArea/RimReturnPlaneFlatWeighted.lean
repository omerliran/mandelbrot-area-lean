module

public import MandelbrotArea.RimReturnPlaneFlatLog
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
# A single bound for the full prefix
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

/-- Weights for a visit anywhere on the shielded prefix. -/
@[expose] public def Bounds (c : ℂ) (k : ℕ) (P : ℝ) : Prop :=
  ∀ n ≤ k, ∀ K : ℝ, 1 ≤ K → ‖Moment.point c k n‖ ≤ K →
    ‖velocity c n - velocity c k‖ ≤ P*(1+Real.log K) ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 → θ ≤ ‖dyn c (n+1)‖ →
      ‖rate c n‖ ≤ P*(1+Real.log K+Real.log (1/θ))

public lemma remove_factor {Z Q : ℝ} (e : 0 < μ) (h : μ*X ≤ 2*Z*Y₁)
    (q : 2*Y₁ ≤ μ*P*Q) (z : 0 ≤ Z) : X ≤ P*Z*Q := by
  apply le_of_mul_le_mul_left _ e
  linarith only [h,mul_le_mul_of_nonneg_right q z]

public theorem weighted (Ω : Source c k r ρ A B δ)
    (m : 1 ≤ M) (d₀ : 2*M ≤ R) (p : Polar.Bound c k M R)
    (t : 1 ≤ T) (q : Duo.Pair c k i j T σ (1/2))
    (d₁ : 0 < d) (v : d < σ) (w : d ≤ 1)
    (H : ∀ z ∈ sphere (Moment.point c k i) d, TestedOn c k M z)
    (μ₀ : 0 < μ) (y : μ ≤ ‖Moment.charge c k j i‖)
    (f : R*(40*π*Real.sqrt (Moment.fraction c i j)) ≤ μ/2)
    (e : 0 < η) (u : (Moment.visits c k k (Moment.point c k i) d).card ≤ N)
    (a : ∀ n ∈ Moment.visits c k k (Moment.point c k i) d, η ≤ ‖dyn c (n+1)‖)
    (q₀ : ∀ {K θ : ℝ}, 1 ≤ K → 0 < θ → θ ≤ 1 →
      2*(R*(132*π*Real.log (40*A*K))+2*(N*(4096*A/η*(T+1)*M))) ≤ μ*P*(1+Real.log K) ∧
      2*(R*max 1 (FlightCut.cap (FlightResponse.slice A (2*R)/K) θ)+
        N*(price A (T+1) M η * A)) ≤ μ*P*(1+Real.log K+Real.log (1/θ))) :
    velocity c i ≠ velocity c j ∧ Bounds c k (P*‖velocity c i - velocity c j‖) := by
  have L {n : ℕ} {K : ℝ} := simultaneous (n:=n) (K:=K) Ω m d₀ p t q d₁ v w H μ₀ y f e u a
  refine ⟨(L q.last t q.right).1,?_⟩
  intro n l K h x
  obtain ⟨_,V,W⟩ := L l h x
  exact ⟨remove_factor μ₀ V (q₀ h one_pos le_rfl).1 (norm_nonneg _),fun θ b j Y ↦
    remove_factor μ₀ (W θ b Y) (q₀ h b j).2 (norm_nonneg _)⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
