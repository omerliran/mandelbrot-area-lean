module

public import MandelbrotArea.RimReturnPlaneSeparatorElapsed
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
# Strong visits in every fixed initial fraction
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

/-- Under failure of coverage, every fixed fraction of a shielded
prefix contains a strong visit at the same scale. There is no
assumption about changes in the distance to centers. -/
public theorem early_strong (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (N : ℕ) :
    ∃ T θ : ℝ, 1 ≤ T ∧ 0 < θ ∧ ∀ᶠ k : ℕ in atTop, Shielded c k B →
      ∃ m, 2^(N+1)*(m+1) ≤ k+1 ∧ ‖critical m c‖ ≤ T*‖critical k c‖ ∧
        θ ≤ ‖dyn c (m+1)‖ := by
  induction N generalizing B with
  | zero =>
    obtain ⟨T,θ,t,q,G⟩ := slice s f b
    refine ⟨T,θ,t,q,?_⟩
    filter_upwards [G 1 one_pos] with k V h
    obtain ⟨i,m,w,_⟩ := V h
    have := w.time
    have := w.order
    exact ⟨m,by rw [pow_one]; omega,w.other,w.floor⟩
  | succ N ih =>
    obtain ⟨T,θ,t,q,G⟩ := slice s f b
    obtain ⟨A,d,a,p,H⟩ := ih (one_le_mul_of_one_le_of_one_le (one_le_pow₀ t (n:=2)) b)
    obtain ⟨L,X⟩ := eventually_atTop.mp H
    obtain ⟨j,l,v⟩ := (Finset.range (L+1)).exists_min_image (fun i ↦ ‖critical i c‖)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    have y := one_pos.trans_le t
    have x := norm_pos_iff.mpr (s.no_center j)
    refine ⟨A*T,d,one_le_mul_of_one_le_of_one_le a t,p,?_⟩
    filter_upwards [G 1 one_pos,Span.Retreat.shrinking s b
      (show 0 < ‖critical j c‖/(2*T) by positivity)] with k V J h
    obtain ⟨i,m,w,_⟩ := V h
    have o := w.time
    have e := w.order
    have R : L ≤ m := by
      by_contra! g
      have M := v m (Finset.mem_range.mpr (by omega))
      have B₀ := (le_div_iff₀ (by positivity)).mp (J h)
      linarith only [M,w.other,B₀,x]
    obtain ⟨n,u,z,r⟩ := X m R (Subperiod.inherited h (by omega) w.other)
    refine ⟨n,?_,?_,r⟩
    · rw [pow_succ',mul_assoc]
      omega
    rw [mul_assoc]
    exact z.trans (mul_le_mul_of_nonneg_left w.other (zero_le_one.trans a))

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
