module

public import MandelbrotArea.RimReturnPlaneSeparatorEarlierDrop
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
# A coverage test using only positions and times of earlier visits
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

/-- Two visits before time i to the same signed neighborhood. -/
@[expose] public def ShortPair (c : ℂ) (i j n N : ℕ) (ε : ℝ) : Prop :=
  ∃ p q : ℕ, p < q ∧ q < i ∧ (N+1)*(q+1) ≤ i+1 ∧ N*(q-p) < n-j ∧
    ∃ o : ℂ, o^2 = 1 ∧ dist (o*critical p c) (critical j c) ≤ ε*‖critical j c‖ ∧
      dist (o*critical q c) (critical j c) ≤ ε*‖critical j c‖

public theorem Earlier.short_pair (s : InfiniteReturns c)
    (w : Earlier c i j n Q N β ε θ) (a : 0 < β) (v : 2 ≤ N) :
    ShortPair c i j n N ε := by
  obtain ⟨A,x,L,X,_,_,U,_,o,O,H⟩ := w
  have P := U.pos
  have Y := Nat.mul_le_mul_right Q v
  have R := mem_closedBall_self (x:=c) (mul_pos a (proximity_pos s.exceptional_mem.2 j)).le
  refine ⟨x+1*Q,x+2*Q,by omega,by omega,?_,?_,o,O,
    to_position (s.no_center j) ((H _ one_pos (by omega)).2 c R),
    to_position (s.no_center j) ((H _ (by decide) v).2 c R)⟩
  · exact (Nat.mul_le_mul_left _ (by omega : x+2*Q+1 ≤ x+N*Q+1)).trans X
  · rwa [show x+2*Q-(x+1*Q) = Q by omega]

/-- A purely spatial test on the orbit before i. Neither a derivative
floor nor any orbit measurements at nearby parameters enter the test. -/
public theorem sparse_coverage (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (p : 0 < δ) (u : 0 < ε) (L N : ℕ) (v : 2 ≤ N)
    (w : ∀ d : ℝ, 0 < d → ∃ k i j n : ℕ, Shielded c k B ∧ i < j ∧ j ≤ k ∧
      ‖critical i c‖ ≤ T*‖critical k c‖ ∧ ‖critical j c‖ ≤ T*‖critical k c‖ ∧
      dist (critical i c) (critical j c) ≤ d*‖critical k c‖ ∧
      n ≤ k+L*(k+1-i) ∧ (1+δ)*proximity c n ≤ proximity c j ∧
      ¬ShortPair c i j n N ε) : Ample c := by
  by_contra f
  obtain ⟨_,_,_,_,_,_,G⟩ := earlier_drop s f b t
  obtain ⟨d,_,r,_,F⟩ := G p (by norm_num : (0:ℝ) < 1/2) (by norm_num) u L N
  obtain ⟨_,_,_,_,y,I,J,V,X,W,M,D,H⟩ := w d r
  obtain ⟨_,_,h⟩ := F y I J V X W M D
  exact H (h.short_pair s (by norm_num) v)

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
