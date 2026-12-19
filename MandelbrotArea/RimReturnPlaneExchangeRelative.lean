module

public import MandelbrotArea.RimReturnPlaneExchangeVelocity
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
# The pole at the first visit measured relative to its charge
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
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
variable {β₀ : ℕ → ℂ}

open FlightResponse (residueColumn squareColumn kernel)
public lemma weighted_charge (s : InfiniteReturns c) (k j i : ℕ) :
    ‖Moment.charge c k j i‖ * ‖Moment.point c k j‖^2 =
      ‖Moment.point c k i‖*‖dyn c (j+1)‖/‖dyn c (i+1)‖ := by
  have a := norm_pos_iff.mpr (s.no_center k)
  have e := norm_pos_iff.mpr (s.no_center i)
  have g := norm_pos_iff.mpr (s.no_center j)
  have w := norm_pos_iff.mpr (s.nonzero i)
  rw [charge_eq s,norm_div,norm_mul,norm_mul,Moment.point,Moment.point,norm_div,norm_div,
    Rescaling.critical_step,Rescaling.critical_step]
  field_simp

public lemma relative_weight (s : InfiniteReturns c)
    (u : ‖a‖ ≤ 4096*A/‖dyn c (i+1)‖) (p : 1 ≤ A)
    (y : ‖Moment.point c k j‖ ≤ T) (v : 0 < η) (e : η ≤ ‖dyn c (j+1)‖) :
    ‖a‖*‖Moment.point c k i‖ ≤ (4096*A*T^2/η)*‖Moment.charge c k j i‖ := by
  have h := one_pos.trans_le p
  calc
    _ ≤ 4096*A/‖dyn c (i+1)‖ * ‖Moment.point c k i‖ :=
      mul_le_mul_of_nonneg_right u (norm_nonneg _)
    _ ≤ 4096*A/η * (‖Moment.charge c k j i‖ * ‖Moment.point c k j‖^2) := by
      rw [weighted_charge s]
      have o := norm_pos_iff.mpr (s.nonzero (i+1))
      field_simp
      linarith only [mul_le_mul_of_nonneg_left e (norm_nonneg (Moment.point c k i))]
    _ ≤ 4096*A/η * (‖Moment.charge c k j i‖ * T^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) y 2) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

@[expose] public def price (A T M η : ℝ) :=
  (4096*A*T^2/η)*(T*M^2+2*M)

public lemma kernel_bound (Ω : Source c k r ρ A B δ) (g : Chain c n β₀)
    (l : i < n) (h : n ≤ k) (y : ‖Moment.point c k j‖ ≤ T) (x : ‖Moment.point c k i‖ ≤ T)
    (v : 0 < η) (e : η ≤ ‖dyn c (j+1)‖) (m : 1 ≤ M) (u : TestedOn c k M z) :
    ‖kernel (residueColumn c k β₀ i) (squareColumn c k i) (critical k c*z/critical i c)‖ ≤
      price A T M η * ‖Moment.charge c k j i‖ := by
  let a := residueColumn c k β₀ i
  let b := squareColumn c k i
  let W := 4096*A*T^2/η * ‖Moment.charge c k j i‖
  have P := one_pos.trans_le Ω.norm
  have t := (norm_nonneg _).trans x
  have G := one_pos.trans_le m
  have F : 0 ≤ W := by unfold W; positivity
  have R : ‖b‖*‖Moment.point c k i‖ ≤ W := relative_weight Ω.returns
    (FlightResponse.square_bound Ω (l.le.trans h)) Ω.norm y v e
  have S : ‖a‖*‖Moment.point c k i‖ ≤ W := relative_weight Ω.returns
    (FlightResponse.residue_bound Ω h g l) Ω.norm y v e
  have J : 1/M ≤ ‖z-Moment.point c k i‖ := by
    rw [← dist_eq_norm,dist_comm]
    exact u.2.2 i (l.le.trans h)
  have D : 0 < ‖z-Moment.point c k i‖ := (one_div_pos.mpr G).trans_le J
  have U : ‖z-Moment.point c k i‖⁻¹ ≤ M := by rwa [← one_div,one_div_le D G]
  have H := congrFun (convert_pair a b (Ω.returns.no_center i) (Ω.returns.no_center k)) z
  rw [H,Moment.pair]
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_pow,norm_pow,div_eq_mul_inv,
    div_eq_mul_inv,← inv_pow]
  change ‖b‖*‖Moment.point c k i‖^2*(‖z-Moment.point c k i‖⁻¹)^2 +
    ‖b-a‖*‖Moment.point c k i‖*‖z-Moment.point c k i‖⁻¹ ≤ _
  have V : ‖b-a‖*‖Moment.point c k i‖ ≤ 2*W := by
    linarith only [R,S,mul_le_mul_of_nonneg_right (norm_sub_le b a) (norm_nonneg (Moment.point c k i))]
  have O : ‖b‖*‖Moment.point c k i‖^2 ≤ W*T := by
    rw [sq,← mul_assoc]
    exact mul_le_mul R x (norm_nonneg _) F
  calc
    _ ≤ W*T*M^2 + 2*W*M := add_le_add
      (mul_le_mul O (pow_le_pow_left₀ (by positivity) U 2) (by positivity) (by positivity))
      (mul_le_mul V U (by positivity) (by positivity))
    _ = _ := by unfold W price; ring

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
