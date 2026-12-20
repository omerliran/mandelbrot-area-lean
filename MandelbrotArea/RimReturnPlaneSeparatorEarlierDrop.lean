module

public import MandelbrotArea.RimReturnPlaneSeparatorPeriodTest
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
# An early progression forced by a distance drop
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

/-- An obstruction using only one period from a bounded list. The
progression occurs before the first visit and its spacing is short
compared to the delay from the second visit to the drop. -/
@[expose] public def Earlier (c : ℂ) (i j n Q N : ℕ) (β ε θ : ℝ) : Prop :=
  N*Q < n-j ∧ ∃ a : ℕ, a+N*Q < i ∧ (N+1)*(a+N*Q+1) ≤ i+1 ∧
    ‖dyn c (a+1)‖ ≤ ε ∧ dist (critical a c) (critical j c) ≤ ε*‖critical j c‖ ∧
    Repeated c j a Q N β ε θ ∧ Repeated c j j Q N β ε θ ∧ Progression c j a Q N β ε

/-- No hypothesis on either derivative. All positions in the early
progression have the same sign relative to the second visit. -/
public theorem earlier_drop (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ A η : ℝ, ∃ J : ℕ, 1 ≤ A ∧ 0 < η ∧
      (∀ k, Shielded c k B → (tests c k A η).card ≤ J) ∧
      ∀ {δ β ε : ℝ}, 0 < δ → 0 < β → β < 1 → 0 < ε → ∀ L N : ℕ,
      ∃ d θ : ℝ, 0 < d ∧ 0 < θ ∧ ∀ {k i j n : ℕ}, Shielded c k B → i < j → j ≤ k →
        ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
        dist (critical i c) (critical j c) ≤ d*‖critical k c‖ →
        n ≤ k + L*(k+1-i) → (1+δ)*proximity c n ≤ proximity c j →
          ∃ m ∈ tests c k A η, Earlier c i j n (m+1) N β ε θ := by
  have b₀ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b
  obtain ⟨α,κ,_,a,e,v,_,V⟩ := last_near_base s f b₀
  have x := one_le_mul_of_one_le_of_one_le (stretch_one e v) t
  have y : 0 < κ^3/256 := by positivity
  obtain ⟨J,Test⟩ := test_count b x y
  refine ⟨_,_,J,x,y,fun _ K ↦ Test s K,?_⟩
  intro δ β ε p g q u L N
  obtain ⟨γ,G,G₀,G₁,G₂⟩ := reserve p g q
  obtain ⟨r,l,r₀,F⟩ := align s f b₀ g q u
  obtain ⟨θ,w,H⟩ := V G₀ G₁ l N
  obtain ⟨d,h,Z⟩ := before_drop s f b t p (lt_min l w) L (4*(N+1))
  refine ⟨d,θ,h,w,?_⟩
  intro k i j n K I U P Y X M D
  obtain ⟨a₀,A,S,E,W⟩ := Z K I U P Y X M D
  have K₀ := transfer_shield K U Y
  have R := norm_nonneg (critical j c)
  have T₀ := A.trans I.le
  have E₀ := E.trans (min_le_left ..)
  have W₀ := W.trans (mul_le_mul_of_nonneg_right (min_le_left ..) R)
  obtain ⟨Q,Q₀,z,B₀⟩ := H K₀ T₀ (E.trans (min_le_right ..))
    (W.trans (mul_le_mul_of_nonneg_right (min_le_right ..) R))
  obtain ⟨m,m₀,rfl⟩ := period_test a e v U Y Q₀
  have C := (B₀ a₀ (Or.inl rfl)).2
  have C₁ := (B₀ j (Or.inr rfl)).2
  have R₀ := C.early
  rw [mul_assoc] at S
  have R₁ := Nat.mul_le_mul_left (N+1) (by omega : a₀+N*(m+1)+1 ≤ 2*(a₀+1))
  rw [mul_left_comm] at R₁
  have R₂ : 4*(a₀+1) ≤ i+1 := by
    have Z₀ : a₀+1 ≤ (N+1)*(a₀+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos N)
    omega
  refine ⟨m,m₀,cap_passes s le_rfl G₀ G₂ D C₁.toQuiet,a₀,by omega,by omega,
    E₀.trans r₀,W₀.trans (mul_le_mul_of_nonneg_right r₀ R),
    C.restrict s G r₀,C₁.restrict s G r₀,?_⟩
  exact F K₀ (by omega) E₀ W₀ (C.restrict s G le_rfl)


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
