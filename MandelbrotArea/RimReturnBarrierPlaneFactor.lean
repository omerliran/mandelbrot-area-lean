module

public import MandelbrotArea.PushRingNorm
public import MandelbrotArea.RimReturnPlaneTest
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
# A radial product bound for zero sets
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
namespace Barrier
open Pushforward.Rings
variable {Z : ℕ → ℂ}

public lemma card (k : ℕ) : (Pushforward.Rings.indices k).card = k := by
  rw [Pushforward.Rings.indices,Nat.card_Ico]; omega

public lemma factorial (k : ℕ) : (k:ℝ)^k ≤ Real.exp 1 ^ k * fac k := by
  have f (n : ℕ) : fac n = n.factorial := by
    induction n with
    | zero => simp [fac,Pushforward.Rings.indices]
    | succ i ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,← ih]
      unfold fac Pushforward.Rings.indices
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ i+1),mul_comm]
  have e := Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k
  rw [← f,div_le_iff₀ (fac_pos k)] at e
  rw [← Real.exp_nat_mul,mul_one]
  exact e

public lemma step (h : 0 < k) : 2*(k:ℝ)^2 ≤ 8^k := by
  have w : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  have q : (2:ℝ) ≤ 2^k := le_self_pow₀ (by norm_num) h.ne'
  calc
    _ ≤ (2:ℝ)^k * (2^k)^2 := by gcongr
    _ = _ := by rw [← pow_mul,mul_comm k, pow_mul, ← mul_pow];norm_num

/-- The ratio is absolute and independent of the number of nodes. -/
@[expose] public def ratio : ℝ := 1/(16*(Real.exp 1)^2)

public lemma ratio_pos : 0 < ratio := by unfold ratio;positivity

public lemma arithmetic (h : 0 < k) (p : 0 < R)
    (q : (R/(2*(k:ℝ)^2))^k * (fac k)^2 ≤ 2*(k:ℝ)^2 * B) :
    (ratio*R)^k ≤ B := by
  have e₀ := ratio_pos
  have k₀ : 0 < (k:ℝ) := by exact_mod_cast h
  have u := pow_le_pow_left₀ (by positivity) (factorial k) 2
  have a : ((k:ℝ)^2)^k ≤ ((Real.exp 1)^2)^k * fac k^2 := by
    rw [← pow_mul,mul_comm 2,pow_mul,← pow_mul (Real.exp 1),mul_comm 2,pow_mul,← mul_pow]
    exact u
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*(k:ℝ)^2)*((Real.exp 1)^2)^k)
  calc
    _ ≤ (8:ℝ)^k*((Real.exp 1)^2)^k*(ratio*R)^k := by gcongr; exact step h
    _ = (R/(2*(k:ℝ)^2))^k * ((k:ℝ)^2)^k := by
      rw [← mul_pow,← mul_pow,← mul_pow]
      congr 1
      unfold ratio
      field_simp
      ring
    _ ≤ (R/(2*(k:ℝ)^2))^k * (((Real.exp 1)^2)^k * fac k^2) := by gcongr
    _ = ((Real.exp 1)^2)^k * ((R/(2*(k:ℝ)^2))^k * (fac k)^2) := by ring
    _ ≤ ((Real.exp 1)^2)^k * (2*(k:ℝ)^2 * B) := by gcongr
    _ = _ := by ring

end Barrier

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
