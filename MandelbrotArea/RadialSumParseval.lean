module

public import MandelbrotArea.RadialSumNodes
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The squared-radius moment and a uniform estimate for aliasing
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

open Lauricella (taylor)

@[expose] public def power (U : ↑components) (i : ℕ) := ‖taylor (extended U) i‖^2
@[expose] public def ray (U : ↑components) (r : ℝ) (i : ℕ) :=
  taylor (extended U) i * (r:ℂ)^i

@[expose] public def correlation (U : ↑components) (r : ℝ) (ij : ℕ × ℕ) :=
  ray U r ij.1 * conj (ray U r ij.2)

@[expose] public def diagonal (U : ↑components) (r : ℝ) :=
  ∑' i, power U i * r^(2*i)

public lemma ray_sum (U : ↑components) (h : 0 ≤ r) (l : r < 1) (b : ‖w‖ = 1) :
    HasSum (fun i ↦ ray U r i * w^i) (extended U ((r:ℂ)*w)) := by
  have v := Collar.spec U
  have t : ‖(r:ℂ)*w‖ < 1 + Collar.width U := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h,b,mul_one]
    exact l.trans (lt_add_of_pos_right _ v.pos)
  exact (expand v.analytic t).congr_fun fun i ↦ by rw [ray,mul_pow,mul_assoc]

public lemma correlation_sum (U : ↑components) (h : 0 ≤ r) (l : r < 1) (b : ‖w‖ = 1) :
    HasSum (fun ij : ℕ × ℕ ↦ mode ij.1 ij.2 (correlation U r ij) w)
      (extended U ((r:ℂ)*w) * conj (extended U ((r:ℂ)*w))) := by
  have a := ray_sum U h l b
  have v := Complex.hasSum_conj'.mpr a
  refine (a.mul v (summable_mul_of_summable_norm a.summable.norm v.summable.norm)).congr_fun ?_
  intro ij
  rw [mode,correlation,map_mul]
  ring

public lemma correlation_summable (U : ↑components) (h : 0 ≤ r) (l : r < 1) :
    Summable (correlation U r) := by
  have t := (correlation_sum U h l (norm_one (α:=ℂ))).summable
  simpa only [mode,one_pow,map_one,mul_one] using t

public lemma diag_term (U : ↑components) (r : ℝ) (i : ℕ) :
    correlation U r (i,i) = (↑(power U i * r^(2*i)):ℂ) := by
  rw [correlation,Complex.mul_conj,Complex.normSq_eq_norm_sq,ray,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,power,pow_right_comm,sq_abs,pow_mul]

public lemma diag_exists (U : ↑components) (h : 0 ≤ r) (l : r < 1) :
    Summable (fun i ↦ power U i * r^(2*i)) := by
  have t := (correlation_summable U h l).comp_injective
    (show Injective (fun i : ℕ ↦ (i,i)) from fun _ _ e ↦ (Prod.mk.inj e).1)
  simp only [Function.comp_def,diag_term] at t
  exact Complex.summable_ofReal.mp t

public lemma diagonal_sum (U : ↑components) (h : 0 ≤ r) (l : r < 1) :
    HasSum (fun ij : ℕ × ℕ ↦ if ij.1 = ij.2 then correlation U r ij else 0)
      (diagonal U r:ℂ) := by
  have y := (correlation_summable U h l).norm
  have t : Summable (fun ij : ℕ × ℕ ↦ if ij.1 = ij.2 then correlation U r ij else 0) := by
    apply Summable.of_norm_bounded y
    intro ij
    split <;> simp
  have v := Complex.hasSum_ofReal.mpr (diag_exists U h l).hasSum
  have i (n : ℕ) : HasSum (fun j ↦ if n = j then correlation U r (n,j) else 0)
      (↑(power U n * r^(2*n)):ℂ) := by
    rw [← diag_term]
    refine (hasSum_ite_eq' n (correlation U r (n,n))).congr_fun ?_
    intro j
    by_cases a : n = j
    · subst j; rfl
    · simp [a]
  exact t.hasSum_iff.mpr ((t.hasSum.prod_fiberwise i).unique v)

public lemma ray_bound (U : ↑components) (i : ℕ) (h : 0 ≤ r) :
    ‖ray U r i‖ ≤ 6 * r^i := by
  have a := Collar.spec U
  have v : ‖taylor (extended U) i‖ ≤ 6 :=
    (taylor_bound a i).trans (div_le_self (by norm_num)
      (one_le_pow₀ (le_add_of_nonneg_right a.pos.le)))
  rw [ray,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_right v (pow_nonneg h _)

public lemma correlation_bound (U : ↑components) (h : 0 ≤ r) (p : 1 ≤ s)
    (i j : ℕ) (v : r*s ≤ x) :
    2 * (‖correlation U r (i,j)‖ * s^(i+j)) ≤ 72 * (x^i * x^j) := by
  have b := zero_le_one.trans p
  rw [correlation,norm_mul,Complex.norm_conj]
  have t := mul_le_mul (ray_bound U i h) (ray_bound U j h) (norm_nonneg _) (by positivity)
  calc
    _ ≤ 2 * ((6*r^i * (6*r^j)) * s^(i+j)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right t (pow_nonneg b _)) (by norm_num)
    _ = 72 * ((r*s)^(i+j)) := by rw [mul_pow,pow_add r]; ring
    _ ≤ _ := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg h b) v _) (by norm_num)

public theorem alias_bound (U : ↑components) (h : 0 ≤ r) (l : r < 1) (p : 1 ≤ s)
    (v : r*s ≤ x) (e : x < 1) (a : 0 < q) :
    ‖average q (fun w ↦ extended U ((r:ℂ)*w) * conj (extended U ((r:ℂ)*w))) -
      (diagonal U r:ℂ)‖ * s^q ≤ 72 * ((1-x)⁻¹ * (1-x)⁻¹) := by
  have t : HasSum (fun ij : ℕ × ℕ ↦ average q (mode ij.1 ij.2 (correlation U r ij)))
      (average q fun w ↦ extended U ((r:ℂ)*w) * conj (extended U ((r:ℂ)*w))) :=
    (hasSum_sum (s:=Finset.range q) (f:=fun k ij ↦
      mode ij.1 ij.2 (correlation U r ij) (rotor q ^ k))
      (a:=fun k ↦ extended U ((r:ℂ)*rotor q ^ k) * conj (extended U ((r:ℂ)*rotor q ^ k)))
      fun k _ ↦ correlation_sum U h l (unit a k)).div_const _
  have z := zero_le_one.trans p
  have u := hasSum_geometric_of_lt_one ((mul_nonneg h z).trans v) e
  have b := (u.mul u (summable_mul_of_summable_norm u.summable.norm u.summable.norm)).mul_left 72
  have y := ((t.sub (diagonal_sum U h l)).mul_right ((s:ℂ)^q)).norm_le_of_bounded b
    (by
      intro ij
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg z]
      exact (average_error a p _ _ _).trans (correlation_bound U h p _ _ v))
  rwa [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg z] at y

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
