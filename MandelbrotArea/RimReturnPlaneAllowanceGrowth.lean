module

public import MandelbrotArea.RimReturnPlaneAllowanceShift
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
# Control the exact nonlinear cost by the path length and relative shifts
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

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

public lemma one_step (s : InfiniteReturns c) (p : ∀ i, 0 ≤ T₀ i)
    (h : ∀ i, ‖(a-c)*partialSum c i-Y₀ i‖ ≤ 2*lag T₀ i)
    (y : ∀ i, ‖Y₀ (i+1)-Y₀ i‖ ≤ 2*(V₀ (i+1)-V₀ i)) (i : ℕ) :
    Response.cost c a (shift c a Y₀) (i+1) ≤
      Response.cost c a (shift c a Y₀) i*(1+24*ratio c T₀ i) +
        12*(V₀ (i+2)-V₀ (i+1)+T₀ i*ratio c T₀ i) := by
  have L := shift_bound h i
  have Q := squared s L (p _)
  have H := shift_ratio s L
  have G := norm_add_le (dyn c (i+1)*(Y₀ (i+2)-Y₀ (i+1))) (shift c a Y₀ i ^ 2)
  rw [norm_mul,norm_pow] at G
  have A := mul_le_mul_of_nonneg_right G
    (by positivity : 0 ≤ ‖dyn c (i+1)‖⁻¹)
  rw [add_mul,mul_right_comm (‖dyn c (i+1)‖),
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (s.nonzero _)),one_mul] at A
  rw [Response.cost,error_identity s]
  linarith only [Q,A,y (i+1),mul_le_mul_of_nonneg_left H
    (Response.nonnegative c a (shift c a Y₀) i)]

public lemma amount_nonnegative (c : ℂ) (p : ∀ i, 0 ≤ T₀ i) (n : ℕ) :
    0 ≤ amount c T₀ n :=
  Finset.sum_nonneg fun i _ ↦ ratio_nonnegative c p i

public lemma charge_nonnegative (c : ℂ) (p : ∀ i, 0 ≤ T₀ i) (n : ℕ) :
    0 ≤ chargeSum c T₀ n :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (p i) (ratio_nonnegative c p i)

/-- Growth bound allowing arbitrarily large total relative shift. -/
public lemma growth (s : InfiniteReturns c) (p : ∀ i, 0 ≤ T₀ i)
    (h : ∀ i, ‖(a-c)*partialSum c i-Y₀ i‖ ≤ 2*lag T₀ i)
    (v : ∀ i, 0 ≤ V₀ i) (w : Monotone V₀)
    (y : ∀ i, ‖Y₀ (i+1)-Y₀ i‖ ≤ 2*(V₀ (i+1)-V₀ i)) (n : ℕ) :
    Response.cost c a (shift c a Y₀) n ≤
      12*(V₀ (n+1)+chargeSum c T₀ n)*Real.exp (24*amount c T₀ n) := by
  induction n with
  | zero =>
    have e : Y₀ 0 = 0 := by simpa [lag,partialSum] using h 0
    rw [initial_size a c e]
    simp only [chargeSum,amount,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,mul_one]
    linarith only [y 0,v 0,v 1]
  | succ i ih =>
    have q := ratio_nonnegative c p i
    have J := Real.add_one_le_exp (24*ratio c T₀ i)
    rw [add_comm] at J
    have W := mul_le_mul ih J (by positivity) (le_trans
      (Response.nonnegative c a (shift c a Y₀) i) ih)
    have E := Real.one_le_exp_iff.mpr
      (mul_nonneg (show (0:ℝ) ≤ 24 by norm_num) (amount_nonnegative c p (i+1)))
    have B := mul_le_mul_of_nonneg_left E
      (add_nonneg (sub_nonneg.mpr (w (Nat.le_succ (i+1)))) (mul_nonneg (p i) q))
    have A : amount c T₀ (i+1) = amount c T₀ i + ratio c T₀ i := Finset.sum_range_succ ..
    have C : chargeSum c T₀ (i+1) = chargeSum c T₀ i + T₀ i*ratio c T₀ i :=
      Finset.sum_range_succ ..
    rw [A,mul_add,Real.exp_add] at B
    rw [A,C,mul_add (24:ℝ),Real.exp_add]
    linarith only [W,B,one_step s p h y i]
end Allowance
end Intervals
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
