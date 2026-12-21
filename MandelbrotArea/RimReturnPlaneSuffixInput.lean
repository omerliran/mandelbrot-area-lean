module

public import MandelbrotArea.RimReturnPlaneSuffixIterate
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
# Signed and absolute responses on a subinterval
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

/-- The signed and unsigned responses start at j. No time
before j contributes to either sum. -/
@[expose] public def linear (c a v : ℂ) (j i : ℕ) : ℂ :=
  v+(partialSum c (i+1)-partialSum c (j+1))*(a-c)

@[expose] public def expense (c a v : ℂ) (j i : ℕ) : ℝ :=
  ‖v‖+(weights c i-weights c j)*dist a c

@[expose] public def track (c a v : ℂ) (j i : ℕ) :=
  (quad a)^[i-j] (critical j c+dyn c j*v)

public lemma linear_step (c a v : ℂ) (j i : ℕ) :
    linear c a v j (i+1)-linear c a v j i = (dyn c (i+1))⁻¹*(a-c) := by
  unfold linear
  rw [partialSum_step (i:=i+1)]
  ring

public lemma expense_step (c a v : ℂ) (j i : ℕ) :
    expense c a v j (i+1)-expense c a v j i = ‖linear c a v j (i+1)-linear c a v j i‖ := by
  unfold expense
  rw [linear_step,norm_mul,norm_inv,weights_step,dist_eq_norm]
  ring

public lemma expense_mono (c a v : ℂ) (j : ℕ) : Monotone (expense c a v j) := by
  refine monotone_nat_of_le_succ fun i ↦ sub_nonneg.mp ?_
  rw [expense_step]
  exact norm_nonneg _

public lemma expense_bound (c a v : ℂ) (l : j ≤ i) :
    ‖linear c a v j i‖ ≤ expense c a v j i := by
  induction i, l using Nat.le_induction with
  | base => simp [linear,expense]
  | succ i _ ih =>
    linarith only [expense_step c a v j i,ih,
      norm_sub_norm_le (linear c a v j (i+1)) (linear c a v j i)]

public lemma trajectory (s : InfiniteReturns c) (u : ε ≤ 1)
    (g : expense c a v j h ≤ R) :
    Trace c j h (track c a v j) (linear c a v j) (expense c a v j) R ε := by
  refine ⟨by simp [track,linear],by simp [linear,expense],?_,?_,?_,?_⟩
  · intro i l _
    rw [linear_step,← mul_assoc,mul_inv_cancel₀ (s.nonzero _),one_mul]
    unfold track
    rw [show i+1-j=(i-j).succ by omega,iterate_succ_apply']
    unfold quad
    ring
  · intro i _ _
    exact (expense_step c a v j i).symm.le
  · intro i l m
    exact (expense_bound c a v l).trans (((expense_mono c a v j) m).trans g)
  intro i l m
  exact (mul_le_of_le_one_left ((norm_nonneg _).trans (expense_bound c a v l)) u).trans
    (((expense_mono c a v j) m).trans g)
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
