module

public import MandelbrotArea.TreeInverseAnnihilator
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
# Absolute divergence separated into congruence classes of the return period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open PowerSeries
local notation "cf" => PowerSeries.coeff
variable {F G : PowerSeries ℂ}

open Renorm
variable {U V : Set ℂ}

/-- Each residue class is either zero throughout or has infinite absolute
mass in its own right. Summability here is unordered over the naturals. -/
public theorem projection_rigidity (s : InfiniteReturns c) (v : Level c q U V) (l : m < q)
    (y : Summable (filteredMass q m c)) : ∀ i, i%q = m → treeMass i c = 0 := by
  let t := Complex.exp (2 * ↑π * Complex.I / ↑q)
  have p : IsPrimitiveRoot t q := Complex.isPrimitiveRoot_exp _ v.pos.ne'
  have d := y.mul_left (q:ℂ)
  have h := summable_vanishes (B:=q * Real.exp (2 * ∑' n, rotationCost c q n)) s d (by
    intro z e
    rw [analyticSum,(projection_eval s p l e).tsum_eq]
    exact rotated_small s v e (p.norm'_eq_one v.pos.ne') p.pow_eq_one m)
  intro i k
  have a := h i
  rw [filteredMass,ite_eq_left k] at a
  exact (mul_eq_zero.mp a).resolve_left (by exact_mod_cast v.pos.ne')

public theorem class_divergence (s : InfiniteReturns c) (v : Level c q U V)
    (h : treeMass i c ≠ 0) : ¬ Summable (filteredMass q (i%q) c) :=
  fun y ↦ h (projection_rigidity s v (Nat.mod_lt _ v.pos) y i rfl)

public theorem multiples_diverge (s : InfiniteReturns c) (v : Level c q U V) :
    ¬ Summable (filteredMass q 0 c) := by
  simpa only [Nat.zero_mod] using class_divergence s v
    (i:=0) (by rw [mass_zero]; exact one_ne_zero)

public lemma mass_one (s : InfiniteReturns c) :
    treeMass 1 c = -(2*c)⁻¹ := by
  have u (n) : critical n c ≠ 0 := by
    intro k
    exact avoids s (n+1) (candidate_iff.mpr ⟨n,by omega,k⟩)
  change treeMass (0+1) c = _
  rw [treeMass,← tree_inverse u,PowerSeries.coeff_mk,tree_step u,potential_zero]
