module

public import MandelbrotArea.RimReturnPlaneSuffixRange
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
# Values and phase derivatives at an intermediate index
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

/-- Information retained upon reaching one end of a block. -/
public structure Prepared (c : ℂ) (j : ℕ) (L P E₅ C : ℝ) : Prop where
  radius : 0 ≤ L
  thickness : 0 < P
  constant : 0 < C
  first : ∀ a : ℂ, dist a c ≤ L → ∀ i < j, critical i a ≠ 0
  error : ∀ a w : ℂ, dist a c ≤ L → dist w a ≤ P →
    ‖(quad a)^[j] w-critical j c-Signed.tangent c a j‖ ≤ E₅*‖dyn c j‖
  phase : ∀ a : ℂ, dist a c ≤ L → ‖dyn a j‖ ≤ C*‖dyn c j‖

public lemma prepared_zero (c : ℂ) (p : 0 < P) (r : 0 ≤ L) :
    Prepared c 0 L P P 1 := by
  refine ⟨r,p,one_pos,by intros;omega,?_,?_⟩
  · intro a w _ h
    have Q : critical 0 = fun z ↦ z := rfl
    rw [Signed.tangent,Q,deriv_id'',iterate_zero_apply,mul_one,sub_sub_sub_cancel_right]
    simpa [dist_eq_norm,dyn,orbit] using h
  intro a _
  simp [dyn,orbit]

/-- Normalized state at the starting index. -/
@[expose] public def start (c a w : ℂ) (j : ℕ) : ℂ :=
  ((quad a)^[j] w-critical j c)/dyn c j

public lemma start_eq (s : InfiniteReturns c) (a w : ℂ) (j : ℕ) :
    critical j c+dyn c j*start c a w j = (quad a)^[j] w := by
  rw [start,mul_div_cancel₀ _ (s.nonzero _),add_sub_cancel]

public lemma track_eq (s : InfiniteReturns c) (a w : ℂ) (l : j ≤ n) :
    track c a (start c a w j) j n = (quad a)^[n] w := by
  rw [track,start_eq s,← iterate_add_apply,Nat.sub_add_cancel l]

public lemma first_order (s : InfiniteReturns c) (a : ℂ) (i : ℕ) :
    Signed.tangent c a i = dyn c i*(partialSum c (i+1)*(a-c)) := by
  rw [Signed.tangent,partialSum,← ratio_up_to (s.nonzero i)]
  field_simp [s.nonzero i]

public lemma start_diff (s : InfiniteReturns c) (U : Prepared c j L P E₅ C)
    (h : dist a c ≤ L) (v : dist w a ≤ P) :
    ‖start c a w j-partialSum c (j+1)*(a-c)‖ ≤ E₅ := by
  have W := U.error a w h v
  rw [first_order s] at W
  unfold start
  rw [show ∀ x y : ℂ, x/dyn c j-y=(x-dyn c j*y)/dyn c j by
    intros; rw [sub_div,mul_div_cancel_left₀ _ (s.nonzero j)],
    norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.nonzero j))]
  exact W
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
