module

public import MandelbrotArea.TreeArithmeticRoot
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.OfScalars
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
# No missing residue classes for the signed tree mass
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h : ℂ → ℂ} {n m q k l i j : ℕ}


open Renorm

namespace Arithmetic

open scoped ComplexConjugate
variable {t : ℂ}

public lemma escape_projection (s : c ∉ M) (p : IsPrimitiveRoot t q) (l : m < q)
    (b : ∀ i, i%q = m → treeMass i c = 0) :
    cleared c t q m =ᶠ[𝓝 0] fun _ ↦ 0 := by
  obtain ⟨r,v,u⟩ := Metric.mem_nhds_iff.mp ((escape_entire s 0).continuousAt.eventually_ne
    (show determinant c 0 ≠ 0 from (determinant_zero c).trans_ne one_ne_zero))
  have y : AnalyticOnNhd ℂ (fun z ↦ (determinant c z)⁻¹) (ball 0 r) := fun z h ↦
    (escape_entire s _).fun_inv (u h)
  filter_upwards [ball_mem_nhds (0:ℂ) v] with z h
  have k (i : ℕ) : ‖t^i*z‖ < r := by
    rw [norm_mul,norm_pow,p.norm'_eq_one (by omega),one_pow,one_mul]
    exact mem_ball_zero_iff.mp h
  have j (i : ℕ) : HasSum (fun n : ℕ ↦ (t^i*z)^n * treeMass n c)
      (determinant c (t^i*z))⁻¹ := by
    simpa only [escape_taylor s,treeMass] using taylor_eval y (k i)
  have a : HasSum (fun _ : ℕ ↦ (0:ℂ)) (projection c t q m z) := by
    refine (hasSum_sum (s:=Finset.range q)
      (f:=fun k i ↦ (conj (t^m))^k * ((t^k*z)^i * treeMass i c))
      (a:=fun k ↦ (conj (t^m))^k * (determinant c (t^k*z))⁻¹)
      (fun k _ ↦ (j k).mul_left _)).congr_fun ?_
    intro i
    rw [project_term p l,filteredMass]
    split
    · next d => rw [b i d,mul_zero,mul_zero]
    · simp
  rw [cleared_eq _ (fun i _ ↦ u (mem_ball_zero_iff.mpr (k i))),
    a.unique hasSum_zero,zero_mul]

public theorem escape_class (s : c ∉ M) (l : m < q) :
    ∃ i, i%q = m ∧ treeMass i c ≠ 0 := by
  by_contra! k
  have p := Complex.isPrimitiveRoot_exp q (by omega)
  obtain ⟨z,u⟩ := cleared_nonzero s (by omega) (p.norm'_eq_one (by omega)) p.pow_eq_one l
  have a := (cleared_analytic s _ _ _).eqOn_of_preconnected_of_eventuallyEq
    (f:=cleared c _ q m) (g:=fun _ ↦ (0:ℂ)) (fun _ _ ↦ analyticAt_const)
    isPreconnected_univ (mem_univ 0) (escape_projection s p l k)
  exact u (a (mem_univ z))

public theorem every_class (s : InfiniteReturns c) (l : m < q) :
    ∃ i, i%q = m ∧ treeMass i c ≠ 0 := by
  by_cases k : treeMass m c = 0
  · obtain ⟨z,w,u⟩ := conjugate s k
    obtain ⟨i,v,b⟩ := escape_class w l
    exact ⟨i,v,fun a ↦ b ((u i).mp a)⟩
  exact ⟨m,Nat.mod_eq_of_lt l,k⟩

end Arithmetic

public theorem every_class_diverges {U V : Set ℂ} (s : InfiniteReturns c)
    (v : Level c q U V) (l : m < q) :
    ¬ Summable (filteredMass q m c) := by
  obtain ⟨i,t,h⟩ := Arithmetic.every_class s l
  exact fun y ↦ h (projection_rigidity s v l y i t)

end
end MandelbrotArea.Periods.Susceptibility
