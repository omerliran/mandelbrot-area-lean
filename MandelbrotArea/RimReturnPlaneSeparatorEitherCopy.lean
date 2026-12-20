module

public import MandelbrotArea.RimReturnPlaneSeparatorEarlyCopy
public import MandelbrotArea.RimReturnGapTubeIsolate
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
# An early weak visit near at least one end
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

/-- No derivative assumption is made on either visit. -/
public theorem either_copy (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < δ) (o : 0 < ε) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ {i n : ℕ}, Shielded c k B → i < k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → i ≤ n → k-i ≤ n+1 →
      (1+δ)*proximity c k ≤ proximity c n →
      (∃ j ≤ i, N*(j+1) ≤ i+1 ∧ ‖dyn c (j+1)‖ ≤ ε ∧
        dist (critical j c) (critical i c) ≤ ε*‖critical k c‖) ∨
      (∃ j < k-i, N*(j+1) ≤ k-i ∧ ‖dyn c (j+1)‖ ≤ ε ∧
        dist (critical j c) (critical k c) ≤ ε*‖critical k c‖) := by
  obtain ⟨θ,z,F⟩ := Sweep.Packet.shielded N b t o
  let C := 256*scaleCost*B^2/θ
  have a := one_pos.trans_le b
  have g := one_pos.trans_le Span.scale_one
  have u : 0 < C := by unfold C;positivity
  filter_upwards [early_copy s f b t p u o N] with k H
  intro i n y I X J L U
  rcases le_total ‖dyn c (i+1)‖ θ with w|w
  · obtain ⟨j,D,G,V,Y,_⟩ := F s y I.le w X
    exact Or.inl ⟨j,D,G,V,Y⟩
  refine Or.inr (H y I X J L U ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left w u.le)
  unfold C
  rw [div_mul_cancel₀ _ z.ne']
  exact PhaseTube.shielded_slope s.exceptional_mem.2 b y

public theorem copy_coverage (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < δ) (o : 0 < ε) (N : ℕ)
    (h : ∃ᶠ k in atTop, Shielded c k B ∧ ∃ i n, i < k ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧ i ≤ n ∧ k-i ≤ n+1 ∧
      (1+δ)*proximity c k ≤ proximity c n ∧
      (∀ j ≤ i, N*(j+1) ≤ i+1 → ‖dyn c (j+1)‖ ≤ ε →
        ε*‖critical k c‖ < dist (critical j c) (critical i c)) ∧
      (∀ j < k-i, N*(j+1) ≤ k-i → ‖dyn c (j+1)‖ ≤ ε →
        ε*‖critical k c‖ < dist (critical j c) (critical k c))) : Ample c := by
  by_contra f
  obtain ⟨k,⟨y,i,n,I,X,J,L,U,V,W⟩,H⟩ :=
    (h.and_eventually (either_copy s f b t p o N)).exists
  rcases H y I X J L U with ⟨j,A,D,E,Y⟩|⟨j,A,D,E,Y⟩
  · exact (V j A D E).not_ge Y
  · exact (W j A D E).not_ge Y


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
