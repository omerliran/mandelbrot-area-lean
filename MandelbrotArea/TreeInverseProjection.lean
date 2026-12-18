module

public import MandelbrotArea.TreeInverseKernel
public import MandelbrotArea.DeterminantBoundary
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Projections onto residue classes of the return period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open scoped ComplexConjugate
open Renorm
variable {U V : Set ℂ} {t u : ℂ}

/-- The depth projection is not divided by the period. -/
@[expose] public def projection (c t : ℂ) (q m : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range q, (conj (t^m))^k * (determinant c (t^k*z))⁻¹

@[expose] public def filteredMass (q m : ℕ) (c : ℂ) (i : ℕ) :=
  if i%q = m then treeMass i c else 0

public theorem mass_eval (s : InfiniteReturns c) (d : ‖z‖ < 1) :
    HasSum (fun i : ℕ ↦ z^i * treeMass i c) (determinant c z)⁻¹ := by
  have a : AnalyticOnNhd ℂ (fun u ↦ (determinant c u)⁻¹) (ball 0 1) := fun u h ↦
    (determinant_analytic s _ h).fun_inv (determinant_ne s (mem_ball_zero_iff.mp h))
  simpa only [atOrigin,PowerSeries.coeff_mk,origin_mass s] using taylor_eval a d

public lemma project_term (p : IsPrimitiveRoot t q) (l : m < q) (z c : ℂ) (i : ℕ) :
    (∑ k ∈ Finset.range q, (conj (t^m))^k * ((t^k*z)^i * treeMass i c)) =
      z^i * ((q:ℂ)*filteredMass q m c i) := by
  have v := Nat.zero_le m |>.trans_lt l
  have e := root_square p (Nat.mod_lt i v) l
  have b : t ^ (i%q) = t^i := by rw [p.eq_orderOf,pow_mod_orderOf]
  rw [b] at e
  have w : (∑ k ∈ Finset.range q, (conj (t^m))^k * ((t^k*z)^i * treeMass i c)) =
      (∑ k ∈ Finset.range q, (t^i * conj (t^m))^k) * (z^i*treeMass i c) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow,mul_pow,pow_right_comm t k i]
    ring
  rw [w,e,filteredMass]
  split <;> ring

public lemma rotated_small (s : InfiniteReturns c) (v : Level c q U V)
    (d : ‖z‖ < 1) (a : ‖t‖ = 1) (b : t^q = 1) (m : ℕ) :
    ‖determinant c z‖ * ‖projection c t q m z‖ ≤
      q * Real.exp (2 * ∑' n, rotationCost c q n) := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg (determinant c z))).trans ?_
  rw [Finset.mul_sum]
  have E (x : ℝ) : q*x = ∑ _ ∈ Finset.range q, x := by simp
  rw [E]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_mul,norm_pow,RCLike.norm_conj,norm_pow,a,one_pow,one_pow,one_mul,norm_inv]
  have x : ‖t^k‖ = 1 := by rw [norm_pow,a,one_pow]
  have y : (t^k)^q = 1 := by rw [pow_right_comm,b,one_pow]
  rw [← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr
    (determinant_ne s (t:=t^k*z) (by rwa [norm_mul,x,one_mul])))]
  exact rotated_det s v d x y

public theorem projection_eval (s : InfiniteReturns c) (p : IsPrimitiveRoot t q) (l : m < q)
    (d : ‖z‖ < 1) :
    HasSum (fun i : ℕ ↦ z^i * ((q:ℂ)*filteredMass q m c i)) (projection c t q m z) := by
  have b (k : ℕ) : ‖t^k*z‖ < 1 := by
    rw [norm_mul,norm_pow,p.norm'_eq_one (by omega),one_pow,one_mul]
    exact d
  refine (hasSum_sum (s:=Finset.range q)
    (f:=fun k i ↦ (conj (t^m))^k * ((t^k*z)^i * treeMass i c))
    (a:=fun k ↦ (conj (t^m))^k * (determinant c (t^k*z))⁻¹)
    (fun k _ ↦ (mass_eval s (b k)).mul_left _)).congr_fun ?_
  exact fun i ↦ (project_term p l z c i).symm

end
end MandelbrotArea.Periods.Susceptibility
