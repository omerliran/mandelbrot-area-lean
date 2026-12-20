module

public import MandelbrotArea.RimReturnPlaneSeparatorAccess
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
# Distance rigidity between any two strong returns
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

/-- On a shielded segment satisfying local estimates, the
distance to earlier centers cannot drop by a fixed fraction over
the remaining window. There is no closeness hypothesis. -/
public theorem Portion.distance (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Tendsto J₁ (L:Filter ι) atTop)
    (w : ∀ᶠ i in (L:Filter ι), Portion c (κ₀ i) (I₀ i) (ν₀ i) B T η)
    (y : ∀ᶠ i in (L:Filter ι), I₀ i ≤ J₁ i ∧ ν₀ i ≤ J₁ i ∧ J₁ i < κ₀ i) :
    ∀ᶠ i in (L:Filter ι), proximity c (J₁ i) < (1+δ)*proximity c (κ₀ i) := by
  obtain ⟨U,ρ,p,G⟩ := Portion.access s f d₀ b t e
  obtain ⟨m,F,q,v⟩ := Portion.active L s e w
  have W : ∀ᶠ i in (L:Filter ι), ν₀ i+1 ≤ κ₀ i := w.mono fun i h ↦
    (Nat.le_add_right _ _).trans_eq h.time
  obtain ⟨C,K,r,k,H⟩ := path_bound L s b (w.mono (fun _ j ↦ j.shield)) W q v m U p
  have j : 0 < 101376*Real.pi*K/ρ := by positivity
  filter_upwards [h.eventually (G C _ r j),H,w,y] with i X Y Z A
  by_contra! o
  obtain ⟨x,n,P,l,l₀,a,D⟩ := X κ₀ I₀ ν₀ i Z A.1 A.2.1 A.2.2 o
  exact D.not_ge (price s κ₀ ν₀ (mark c κ₀ I₀) i p k (Y x n P) l₀ a)

public theorem distance (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (d₀ : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Tendsto J₁ (L:Filter ι) atTop)
    (w : ∀ᶠ i in (L:Filter ι), Ends c (κ₀ i) (I₀ i) (ν₀ i) B T η)
    (y : ∀ᶠ i in (L:Filter ι), I₀ i ≤ J₁ i ∧ ν₀ i ≤ J₁ i ∧ J₁ i < κ₀ i) :
    ∀ᶠ i in (L:Filter ι), proximity c (J₁ i) < (1+δ)*proximity c (κ₀ i) := by
  obtain ⟨d,p,H⟩ := portions s b t e
  exact Portion.distance L s f d₀ b t p h (w.mono (fun _ a ↦ H a)) y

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
