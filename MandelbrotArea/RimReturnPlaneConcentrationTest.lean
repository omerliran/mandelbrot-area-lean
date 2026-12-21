module

public import MandelbrotArea.RimReturnPlaneConcentrationEarlier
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
# Coverage tests with a joint velocity moment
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

namespace Allowance

variable {T₀ : ℕ → ℝ}

namespace Concentration
open Coupling

/-- The moment hypothesis replaces all individual signed-sum bounds
in the coverage test. The second visit may be earlier or later. -/
public theorem moment_coverage (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < ε)
    (h : ∀ δ > (0:ℝ), ∃ k l i : ℕ, ∃ K : ℝ, Shielded c k B ∧
      0 < K ∧ speeds c k ≤ K ∧ moment c k ≤ ‖critical k c‖^2*K^2 ∧
      Spike c k l T K ε ∧ i ≤ k ∧ i ≠ l ∧
      dist (critical i c) (critical l c) ≤ δ*‖critical k c‖) : Ample c := by
  by_contra f
  obtain ⟨θ,v,G⟩ := eliminate_distance b
  obtain ⟨d,y,H⟩ := isolated s f b t v e
  obtain ⟨k,l,i,K,U,p,q,a,Q,I,z,W⟩ := h d y
  exact W.not_gt ((H U (G s U p q a) Q).1 i I z)

/-- Any missing inverse at the spike, on arbitrarily small relative
disks, suffices as well. -/
public theorem moment_inverse (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (e : 0 < ε)
    (h : ∀ δ > (0:ℝ), ∃ k l n : ℕ, ∃ K : ℝ, Shielded c k B ∧
      0 < K ∧ speeds c k ≤ K ∧ moment c k ≤ ‖critical k c‖^2*K^2 ∧
      Spike c k l T K ε ∧ n ≤ l ∧ ¬Backward.Inverse c (critical l c)
        (critical (l-n) c) n (δ*‖critical k c‖)) : Ample c := by
  by_contra f
  obtain ⟨θ,v,G⟩ := eliminate_distance b
  obtain ⟨d,y,H⟩ := isolated s f b t v e
  obtain ⟨k,l,n,K,U,p,q,a,Q,I,z⟩ := h d y
  exact z ((H U (G s U p q a) Q).2 n I)

/-- A close pair need not include the spike if the first time is
strong and precedes it. -/
public theorem moment_pair (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (g : 0 < η) (e : 0 < ε)
    (h : ∀ δ > (0:ℝ), ∃ k l i j : ℕ, ∃ K M : ℝ, Shielded c k B ∧
      0 < K ∧ speeds c k ≤ K ∧ moment c k ≤ ‖critical k c‖^2*K^2 ∧
      Spike c k l M K ε ∧ i ≤ l ∧ η ≤ ‖dyn c (i+1)‖ ∧ ‖Moment.point c k i‖ ≤ T ∧
      j ≤ k ∧ j ≠ i ∧ dist (critical j c) (critical i c) ≤ δ*‖critical k c‖) :
    Ample c := by
  by_contra f
  obtain ⟨θ,v,G⟩ := eliminate_distance b
  obtain ⟨d,y,H⟩ := earlier_isolated s f b t g v e
  obtain ⟨k,l,i,j,K,M,U,p,q,a,Q,I,X,Y,J,z,W⟩ := h d y
  have L := H U (G s U p q a) Q I X Y J z
  rw [Moment.point,Moment.point,scale_dist,lt_div_iff₀ (norm_pos_iff.mpr (s.no_center k))] at L
  exact W.not_gt L
end Concentration
end Allowance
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
