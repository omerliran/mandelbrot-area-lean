module

public import MandelbrotArea.RimReturnPlaneSeparatorOutputSlope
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
# Comparing derivatives at successive visits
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

public theorem upper_compare (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c →
      Shielded c k B → i < j → j ≤ k →
      ‖critical i c‖ ≤ T*‖critical k c‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      (∀ x, (quad c)^[j-i] x = 0 → d*‖critical k c‖ ≤ dist x (critical i c)) →
      ‖dyn c (j+1)‖ ≤ C*‖dyn c (i+1)‖ := by
  obtain ⟨α,o,a,F⟩ := Extension.base b
  obtain ⟨ρ,v,G⟩ := orbit_floor t p o
  have u := one_pos.trans_le t
  refine ⟨4*T^2/(ρ*d)*(T/α),by positivity,?_⟩
  intro c k i j s y I J W Z H
  have r := norm_pos_iff.mpr (s.no_center k)
  have b₀ := F s.exceptional_mem.2 y
  have P := G r W (Nat.sub_pos_of_lt I) (fun l m ↦ b₀.earlier l (by omega)) H
  have A := output_slope (mul_pos v r) (mul_pos p r) P
  rw [critical_split,Nat.add_sub_of_le I.le] at A
  have R : ‖mulAt c (critical i c) (j-i)‖ ≤ 4*T^2/(ρ*d) := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos r)
    linarith only [A,pow_le_pow_left₀ (norm_nonneg _) Z 2]
  have V : ‖critical j c‖ ≤ T/α*‖critical i c‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ o]
    linarith only [mul_le_mul_of_nonneg_right Z o.le,
      mul_le_mul_of_nonneg_left (b₀.earlier _ (I.le.trans J)) u.le]
  have E := dyn_tail c i (j-i)
  rw [Nat.add_sub_of_le I.le] at E
  rw [critical_step,critical_step,E,norm_mul]
  have G₀ := mul_le_mul V R (norm_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right G₀ (norm_nonneg (dyn c i))]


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
