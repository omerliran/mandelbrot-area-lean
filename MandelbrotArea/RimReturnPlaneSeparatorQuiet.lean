module

public import MandelbrotArea.RimReturnPlaneSeparatorLagPhase
public import MandelbrotArea.RimReturnGapNearLabels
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
# A finite test for the lag at a weak visit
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

open Extension
variable {y₀ : ℕ × ℂ} {y₁ : ι → ℕ × ℂ}

/-- A lag whose visit ratio, derivative ratio and logarithmic
derivative can be tested on the critical orbit alone. -/
public structure Quiet (c : ℂ) (k i Q N : ℕ) (β ε : ℝ) : Prop where
  pos : 0 < Q
  short : Q ≤ i
  early : N*Q ≤ i+1
  clear : Schottky.clear c (β*proximity c k) (i + N*Q + 1)
  neutral : dist ‖dyn c (i+Q+1) / dyn c (i+1)‖ 1 < ε
  rate : proximity c k * ‖Prefix.rate c i - Prefix.rate c (i+Q)‖ < ε
  signed : ∃ o : ℂ, o^2 = 1 ∧ ∀ a ∈ closedBall c (β*proximity c k),
    dist (o*(critical (i+Q) a / critical i a)) 1 ≤ ε
  constant : ∀ a ∈ closedBall c (β*proximity c k),
    dist (dyn c (i+Q+1) / dyn c (i+1)) (dyn a (i+Q+1) / dyn a (i+1)) < ε

public lemma shifted_dyn (s : InfiniteReturns c) (i Q : ℕ) :
    dyn c (i+Q+1) / dyn c (i+1) = mulAt c (critical (i+1) c) Q := by
  have h : dyn c (i+1) ≠ 0 := (no_short_of_out s.exceptional_mem.2 _).nonzero
  rw [show i+Q+1 = Q+(i+1) by omega,dyn_add c (i+1) Q,mul_div_cancel_right₀ _ h]
  exact (state _ _ _).2.deriv

public theorem Matching.quiet (hw : Matching l c κ₀ I₀ y₁ B T α κ₁ m)
    (f : ¬Ample c ∨ ∀ n : ℕ, ∀ᶠ v in l, I₀ v + n*(y₁ v).1 ≤ κ₀ v)
    (p : 0 < β) (q : β < 1) (u : 0 < ε) (N : ℕ) :
    ∀ᶠ v in l, Quiet c (κ₀ v) (I₀ v) (y₁ v).1 N β ε := by
  obtain ⟨σ₁,g⟩ := hw.guarded f
  have s := hw.infinite
  filter_upwards [hw.visits _ u N,hw.room p q N (f.imp_right fun t ↦ t N),
      Metric.tendsto_nhds.mp hw.shifted ε u,(hw.rate f).eventually (gt_mem_nhds u),
      g.step,g.flat s p q u,g.phase_flat s (hw.neutral g) p q u]
    with v V R H W G F A
  refine ⟨V.2.2.2.2.1.pos,V.2.2.1,V.2.2.2.1,R,?_,W,⟨σ₁ v,G.2,?_⟩,A⟩
  · rwa [shifted_dyn s]
  intro a t
  rw [← relative_at_one (Nat.le_add_right ..)]
  exact F _ t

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
