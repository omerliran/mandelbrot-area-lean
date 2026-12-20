module

public import MandelbrotArea.RimReturnPlaneSeparatorQuietShrink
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
# A common periodic point for an earlier weak visit and a terminal return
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

/-- A close earlier weak visit and the final visit have the same
period and the same nearby periodic point. The final derivative is unrestricted. -/
public theorem last_near_base (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      (∀ k, Shielded c k B → Base c k (α*‖critical k c‖)) ∧
      ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ θ : ℝ, 0 < θ ∧ ∀ {k i : ℕ}, Shielded c k B → i ≤ k →
        ‖dyn c (i+1)‖ ≤ θ → dist (critical i c) (critical k c) ≤ θ*‖critical k c‖ →
          ∃ Q ∈ periods c k (α*‖critical k c‖) κ, ∃ z, ∀ j, j = i ∨ j = k →
            Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j (Q,z) ∧
            Repeated c k j Q N β ε θ := by
  obtain ⟨α,κ,_,o,d,e,v,V₀,_,W⟩ := all_near_base s b (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨α,κ,o,d,e,v,V₀,?_⟩
  intro β ε p q u N
  obtain ⟨θ,r,F⟩ := W (Nat.zero_lt_one) p q u N
  obtain ⟨n,G⟩ := eventually_atTop.1 F
  obtain ⟨η,h,H⟩ := initial_floor s n
  refine ⟨min η (min θ 1),lt_min h (lt_min r one_pos),?_⟩
  intro k i y I X Z
  have K := (H _ (X.trans (min_le_left ..))).trans I
  have R := norm_nonneg (critical k c)
  have a : min η (min θ 1) ≤ θ := (min_le_right ..).trans (min_le_left ..)
  have U := Z.trans (mul_le_mul_of_nonneg_right a R)
  have Y : ‖critical i c‖ ≤ 2*‖critical k c‖ := by
    have V : min η (min θ 1) ≤ 1 := (min_le_right ..).trans (min_le_right ..)
    rw [dist_eq_norm] at Z
    linarith only [Z,norm_sub_norm_le (critical i c) (critical k c),
      mul_le_mul_of_nonneg_right V R]
  obtain ⟨Q,m,z,D⟩ := G k K y i I Y (X.trans a)
  refine ⟨Q,m,z,?_⟩
  rintro j (rfl|rfl)
  · have L := D _ le_rfl I Y (by rw [dist_self];exact mul_nonneg r.le R) (Or.inl f)
    exact ⟨L.1,L.2.reduce a⟩
  have L := D _ I le_rfl (by linarith only [R]) U (Or.inl f)
  exact ⟨L.1,L.2.reduce a⟩


public theorem last_near (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B) :
    ∃ α κ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < κ ∧ κ < 1 ∧
      ∀ {β ε : ℝ}, 0 < β → β < 1 → 0 < ε → ∀ N : ℕ,
      ∃ θ : ℝ, 0 < θ ∧ ∀ {k i : ℕ}, Shielded c k B → i ≤ k →
        ‖dyn c (i+1)‖ ≤ θ → dist (critical i c) (critical k c) ≤ θ*‖critical k c‖ →
          ∃ Q ∈ periods c k (α*‖critical k c‖) κ, ∃ z, ∀ j, j = i ∨ j = k →
            Sweep.NearlyNeutral.Match c k N (α*‖critical k c‖) κ 1 ε j (Q,z) ∧
            Quiet c k j Q N β ε := by
  obtain ⟨α,κ,o,d,e,v,_,W⟩ := last_near_base s f b
  refine ⟨α,κ,o,d,e,v,?_⟩
  intro β ε p q u N
  obtain ⟨θ,r,F⟩ := W p q u N
  refine ⟨θ,r,?_⟩
  intro k i K I X G
  obtain ⟨Q,U,x,D⟩ := F K I X G
  exact ⟨Q,U,x,fun j h ↦ ⟨(D j h).1,(D j h).2.toQuiet⟩⟩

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
