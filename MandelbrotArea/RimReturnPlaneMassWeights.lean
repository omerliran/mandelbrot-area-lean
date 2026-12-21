module

public import MandelbrotArea.RimReturnPlaneMassSum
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

/-!
# Unconditional accounting of the earlier sum and the center term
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

public lemma scale_cost (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      ‖critical k c‖^2/proximity c k ≤ C*weights c k := by
  obtain ⟨K,v,H⟩ := RootFloor.weight_compare
  refine ⟨B*K,one_le_mul_of_one_le_of_one_le b v,?_⟩
  intro c k s E
  obtain ⟨z,⟨i,l,Y⟩,D⟩ := H s.exceptional_mem.2 k
  rw [div_le_iff₀ (proximity_pos s.exceptional_mem.2 k)]
  exact (E _ l z Y).trans ((mul_le_mul_of_nonneg_left D (zero_le_one.trans b)).trans_eq (by ring))

/-- A single tolerance works for every index. The estimate with
the full sum of absolute values no longer contains a parameter
derivative or a distance to a center. -/
public theorem cancellation (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (v : 1 < A) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
      Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      ∀ n ≤ k, ∀ M : ℝ, 1 ≤ M → ‖critical n c‖ ≤ M*‖critical k c‖ →
        ‖dyn c (n+1)‖*‖partialSum c (n+1)‖ ≤
          ε*M^2*(1+Real.log M)*weights c k := by
  obtain ⟨C,q,D⟩ := scale_cost b
  have z := one_pos.trans_le q
  obtain ⟨_,d,_,o,H⟩ := single_sum s f b t p v (show 0 < ε/(1+C) by positivity) 1
  refine ⟨d,o,?_⟩
  intro k i j U W R n l M a Y
  obtain ⟨h,g,_,_,_,J⟩ := H U W R
  have L := Real.log_nonneg a
  have V := D s U
  have Z : ‖partialSum c (h+1)‖ + (1+Real.log M)*(‖critical k c‖^2/proximity c k)
      ≤ (1+C)*(1+Real.log M)*weights c k := by
    linarith only [mul_le_mul_of_nonneg_left V (show 0 ≤ 1+Real.log M by positivity),
      partialSum_le (a:=c) (Nat.succ_le_succ g.le),mul_nonneg L (weights_pos c k).le]
  exact (J n l M a Y).trans ((mul_le_mul_of_nonneg_left Z
    (show 0 ≤ ε/(1+C)*M^2 by positivity)).trans_eq (by field_simp))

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
