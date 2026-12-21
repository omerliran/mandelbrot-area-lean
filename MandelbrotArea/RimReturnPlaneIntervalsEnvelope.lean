module

public import MandelbrotArea.RimReturnPlaneIntervalsDisjoint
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
/-!
# Interpolation by a path of prescribed variation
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

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

/-- Select a real number in each prescribed interval. The change
between any two selections is controlled by the prescribed clock V.
This also works when different times have the same clock value. -/
public theorem scalar
    (h : ∀ i j, |U₀ j-U₀ i| ≤ R₀ i+R₀ j+|V₀ j-V₀ i|) :
    ∃ f : ℕ → ℝ, (∀ i, |U₀ i-f i| ≤ R₀ i) ∧
      ∀ i j, |f j-f i| ≤ |V₀ j-V₀ i| := by
  let G := fun i j ↦ U₀ j+R₀ j+|V₀ j-V₀ i|
  have J : ∀ i j, U₀ i-R₀ i ≤ G i j := by
    intro i j
    unfold G
    linarith only [(abs_le.mp (h i j)).1]
  have b (i) : BddBelow (range (G i)) := by
    refine ⟨U₀ i-R₀ i,?_⟩
    rintro _ ⟨j,rfl⟩
    exact J i j
  let f := fun i ↦ ⨅ j, G i j
  have A (i j : ℕ) : f j-f i ≤ |V₀ j-V₀ i| := by
    rw [sub_le_comm]
    apply le_ciInf
    intro k
    have X : f j ≤ G j k := ciInf_le (b j) k
    unfold G at X ⊢
    rw [abs_sub_comm (V₀ j) (V₀ i)]
    linarith only [X,abs_sub_le (V₀ k) (V₀ i) (V₀ j)]
  refine ⟨f,?_,?_⟩
  · intro i
    have X : f i ≤ G i i := ciInf_le (b i) i
    have Y : U₀ i - R₀ i ≤ f i := le_ciInf (J i)
    unfold G at X
    rw [sub_self,abs_zero] at X
    exact abs_le.mpr ⟨by linarith only [X],by linarith only [Y]⟩
  intro i j
  have U := A j i
  rw [abs_sub_comm] at U
  exact abs_le.mpr ⟨by linarith only [U],A i j⟩

/-- A complex path via the two scalar selections. Both the
radii and the variation have a factor of at most two. -/
public theorem complex
    (h : ∀ i j, ‖S₀ j-S₀ i‖ ≤ R₀ i+R₀ j+|V₀ j-V₀ i|) :
    ∃ f : ℕ → ℂ, (∀ i, ‖S₀ i-f i‖ ≤ 2*R₀ i) ∧
      ∀ i j, ‖f j-f i‖ ≤ 2*|V₀ j-V₀ i| := by
  obtain ⟨a,p,q⟩ := scalar (U₀:=fun i ↦ (S₀ i).re)
    (fun i j ↦ (Complex.abs_re_le_norm _).trans (h i j))
  obtain ⟨b,r,t⟩ := scalar (U₀:=fun i ↦ (S₀ i).im)
    (fun i j ↦ (Complex.abs_im_le_norm _).trans (h i j))
  refine ⟨fun i ↦ ⟨a i,b i⟩,?_,?_⟩
  · intro i
    rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (p i) (r i))
  intro i j
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (q i j) (t i j))
end Intervals
end Response
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
