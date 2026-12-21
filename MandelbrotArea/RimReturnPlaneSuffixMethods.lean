module

public import MandelbrotArea.RimReturnPlaneSuffixBlocks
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
# Two geometric ways to verify one block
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

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}
open Intervals Intervals.Allowance Intervals.Allowance.Tangent
open Intervals.Allowance.Tangent.Signed
variable {D₅ E₅ F₅ R₅ : ℝ}

/-- One injective disk in the phase plane suffices for all
subintervals. -/
public lemma from_source
    (h : InjOn ((quad c)^[k-j]) (ball (critical j c) (4*L*‖dyn c j‖))) :
    Wide c k j L := by
  intro i n l m u
  have w : InjOn ((quad c)^[k-i] ∘ (quad c)^[i-j])
      (ball (critical j c) (4*L*‖dyn c j‖)) := by
    rw [← iterate_add,show k-i+(i-j)=k-j by omega]
    exact h
  have H := koebe_quarter' ((iterate_entire c (i-j)).mono (subset_univ _)) w.of_comp
  have A : (quad c)^[i-j] (critical j c) = critical i c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have Z : 4*L*‖dyn c j‖*‖deriv ((quad c)^[i-j]) (critical j c)‖/4=L*‖dyn c i‖ := by
    rw [(state _ _ _).2.deriv,Visits.chain_rule l,norm_mul]
    change 4*L*‖dyn c j‖*‖mulAt c (critical j c) (i-j)‖/4 = _
    ring
  rw [A,Z] at H
  have B : InjOn ((quad c)^[k-i]) (ball (critical i c) (L*‖dyn c i‖)) := by
    rintro _ a _ b e
    obtain ⟨x,X,rfl⟩ := H a
    obtain ⟨y,Y,rfl⟩ := H b
    exact congrArg _ (w X Y e)
  rw [show k-i=k-n+(n-i) by omega,iterate_add] at B
  exact B.of_comp

public lemma by_gap (s : InfiniteReturns c) (l : j ≤ n)
    (p : 0 < R) (e : 0 < ε) (u : ε ≤ 1)
    (q : E₅+L*(‖partialSum c (j+1)‖+(weights c n-weights c j)) ≤ R)
    (Z : ∀ m < n-j, 32768*R/ε*‖dyn c n‖ ≤ dist (critical m c) (critical n c)) :
    Block c j n L E₅ R ε := by
  refine ⟨l,p,e,u,q,from_gap s (by positivity) (fun m b ↦ ?_)⟩
  rw [show 4*(4096*(2*R)/ε)=32768*R/ε by ring]
  exact Z m b

public lemma by_source (l : j ≤ n)
    (p : 0 < R) (e : 0 < ε) (u : ε ≤ 1)
    (q : E₅+L*(‖partialSum c (j+1)‖+(weights c n-weights c j)) ≤ R)
    (H : InjOn ((quad c)^[n-j]) (ball (critical j c) (32768*R/ε*‖dyn c j‖))) :
    Block c j n L E₅ R ε := by
  refine ⟨l,p,e,u,q,from_source ?_⟩
  rw [show 4*(4096*(2*R)/ε)=32768*R/ε by ring]
  exact H
end Suffix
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
