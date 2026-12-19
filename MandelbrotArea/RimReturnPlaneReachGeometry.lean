module

public import MandelbrotArea.RimReturnPlaneReachThin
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
# A test only at accumulation points and at infinity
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
namespace Reach

open Duo

/-- Check the remaining postcritical set at infinity and near the
nonisolated forbidden positions only. -/
public structure Accumulation (U D : Set ℂ) : Prop where
  test : ∀ x, x ∉ D → ¬Isolated D x → x ∈ loose (uncovered ∅ U D)
  far : ∃ R : ℝ, (closedBall 0 R)ᶜ ⊆ loose (uncovered ∅ U D)

public theorem no_wall (g : Accumulation (postLimit l c κ₀) (clear l c κ₀))
    (f : ∀ x : ℂ, Isolated (clear l c κ₀) x → filled l c κ₀ x) :
    ∃ S ⊆ clear l c κ₀, IsCompact S ∧ ¬∃ W, Wall l c κ₀ S W := by
  let V := loose (uncovered ∅ (postLimit l c κ₀) (clear l c κ₀))
  obtain ⟨R,r⟩ := g.far
  have k : IsCompact Vᶜ := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    loose_open.isClosed_compl (compl_subset_comm.mp r)
  obtain ⟨S,j,v,m⟩ := collect (c:=c) (κ₀:=κ₀) (l:=l) k
    (fun x a n ↦ f x (Classical.byContradiction fun z ↦ a (g.test x n z)))
  refine ⟨S,j,v,?_⟩
  rintro ⟨W,w⟩
  have u : ∀ x, x ∈ loose (frontier W) := by
    intro x
    by_cases i : x ∈ V
    · obtain ⟨O,o,p,t⟩ := i
      refine ⟨O,o,p,?_⟩
      exact fun I b e ↦ t I (fun _ a ↦ ⟨⟨notMem_empty _,(w.blocked (b a).1).2⟩,(b a).2⟩) e
    exact m w Subset.rfl i
  exact w.not_thin (fun I a b ↦
    loose_separated isClosed_frontier I (fun x i ↦ ⟨a i,u x⟩) b)

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
