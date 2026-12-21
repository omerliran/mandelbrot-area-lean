module

public import MandelbrotArea.RimReturnPlaneSuffixInitial
public import MandelbrotArea.RimReturnPlaneSuffixPhase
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
# Keeping the signed input at each cut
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

/-- The width is spent on the signed input at the left endpoint,
new absolute mass, and error already incurred. -/
public structure Block (c : ℂ) (j n : ℕ) (L E₅ R ε : ℝ) : Prop where
  order : j ≤ n
  radius : 0 < R
  pos : 0 < ε
  cap : ε ≤ 1
  input : E₅+L*(‖partialSum c (j+1)‖+(weights c n-weights c j)) ≤ R
  disk : Wide c n j (4096*(2*R)/ε)

public lemma cost (s : InfiniteReturns c) (U : Prepared c j L P E₅ C)
    (V : Block c j n L E₅ R ε) (h : dist a c ≤ L) (v : dist w a ≤ P) :
    expense c a (start c a w j) j n ≤ R := by
  have T := start_diff s U h v
  have H := norm_sub_norm_le (start c a w j) (partialSum c (j+1)*(a-c))
  rw [norm_mul,← dist_eq_norm] at H
  unfold expense
  linarith only [H,T,V.input,mul_le_mul_of_nonneg_left h (norm_nonneg (partialSum c (j+1))),
    mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (weights_mono c V.order))]

public lemma Block.estimate (s : InfiniteReturns c) (V : Block c j n L E₅ R ε)
    (l : j ≤ i) (m : i ≤ n) (q : expense c a v j n ≤ R) :
    ‖track c a v j i-critical i c-dyn c i*linear c a v j i‖ ≤ ε*R*‖dyn c i‖ := by
  have b := ((expense_mono c a v j) m).trans q
  exact (affine_wide s (mul_pos two_pos V.radius) V.pos V.cap V.disk le_rfl l m
    (b.trans (by linarith only [V.radius]))).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left b V.pos.le) (norm_nonneg _))

public lemma accumulated (s : InfiniteReturns c) (U : Prepared c j L P E₅ C)
    (V : Block c j n L E₅ R ε) (h : dist a c ≤ L) (v : dist w a ≤ P) :
    ‖(quad a)^[n] w-critical n c-Signed.tangent c a n‖ ≤
      (E₅+ε*R)*‖dyn c n‖ := by
  have G := Block.estimate s V V.order le_rfl (cost s U V h v)
  rw [track_eq s a w V.order] at G
  let Z := (quad a)^[n] w-critical n c-dyn c n*linear c a (start c a w j) j n
  let X := start c a w j-partialSum c (j+1)*(a-c)
  have D : (quad a)^[n] w-critical n c-Signed.tangent c a n = Z+dyn c n*X := by
    rw [first_order s]
    unfold Z X linear
    ring
  rw [D]
  apply (norm_add_le ..).trans
  rw [norm_mul,add_mul,mul_comm E₅,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (start_diff s U h v) (norm_nonneg _)) G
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
