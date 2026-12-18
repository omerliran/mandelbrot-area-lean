module

public import MandelbrotArea.RadialSumKernel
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

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
/-!
# Two zeta constants for the satellite sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

open Polynomial
variable {F : ℂ → ℝ} {A : ℝ}

/-- Apéry's constant, with the zero term omitted by real division. -/
@[expose] public def apery := ∑' n : ℕ, 1 / (n:ℝ)^3
@[expose] public def fourth := π^4/90

public lemma third_value : HasSum (fun n : ℕ ↦ 1 / (n:ℝ)^3) apery :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).hasSum

public lemma fourth_value : HasSum (fun n : ℕ ↦ 1 / (n:ℝ)^4) fourth := hasSum_zeta_four

public lemma positive : 0 < fourth := by unfold fourth; positivity

public lemma discounted : apery < 2*fourth := by
  have a : apery ≤ π^2/6 := by
    apply hasSum_le _ third_value hasSum_zeta_two
    intro n
    rcases n.eq_zero_or_pos with rfl|e
    · simp
    have b : 1 ≤ (n:ℝ) := by exact_mod_cast e
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ b (by decide))
  have e := Real.pi_gt_three
  have t : 15/2 < π^2 := by nlinarith
  unfold fourth
  exact a.trans_lt (by nlinarith [mul_lt_mul_of_pos_right t (sq_pos_of_pos Real.pi_pos)])

/-- Nontrivial roots of unity. -/
public abbrev Turn := {w : ℂ | 1 < orderOf w}

@[expose] public def weight (w : Turn) := 1/(orderOf w.val:ℝ)^4

@[expose] public def charge (F : ℂ → ℝ) (q : ℕ) (w : ℂ) : ℝ :=
  (if w ∈ nontrivial q then F w else 0) / (q:ℝ)^4

public lemma power (h : 0 < q) :
    w ∈ nontrivial q ↔ 1 < orderOf w ∧ orderOf w ∣ q := by
  refine ⟨divisors h,?_⟩
  rintro ⟨a,b⟩
  exact Finset.mem_erase.mpr ⟨fun e ↦ by simp [e] at a,
    (mem_nthRootsFinset h _).mpr (orderOf_dvd_iff_pow_eq_one.mp b)⟩

public lemma rows (F : ℂ → ℝ) (q : ℕ) :
    HasSum (charge F q) ((∑ w ∈ nontrivial q, F w)/(q:ℝ)^4) := by
  have e : (∑ w ∈ nontrivial q, charge F q w) = (∑ w ∈ nontrivial q, F w)/(q:ℝ)^4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun w h ↦ by simp [charge,h])
  rw [← e]
  exact hasSum_sum_of_ne_finset_zero (fun w h ↦ by simp [charge,h])

public lemma columns (F : ℂ → ℝ) (w : Turn) :
    HasSum (fun q ↦ charge F q w.val) (fourth * (weight w * F w)) := by
  let d := orderOf w.val
  have p : 0 < d := zero_lt_one.trans w.property
  have a : Injective (fun n : ℕ ↦ d*n) := fun _ _ e ↦ Nat.eq_of_mul_eq_mul_left p e
  have b (n : ℕ) (h : n ∉ range (fun n : ℕ ↦ d*n)) : charge F n w.val = 0 := by
    rcases n.eq_zero_or_pos with rfl|e
    · simp [charge]
    have v : w.val ∉ nontrivial n := fun y ↦
      let ⟨k,z⟩ := (power e).mp y |>.2
      h ⟨k,z.symm⟩
    simp [charge,v]
  apply (a.hasSum_iff b).mp
  refine (fourth_value.mul_right (weight w * F w)).congr_fun ?_
  intro n
  rcases n.eq_zero_or_pos with rfl|e
  · simp [charge]
  have t : w.val ∈ nontrivial (d*n) := (power (Nat.mul_pos p e)).mpr ⟨w.property,dvd_mul_right _ _⟩
  simp only [Function.comp_apply,charge,t,ite_true,weight,d,Nat.cast_mul,mul_pow]
  ring

public lemma restricted_rows (F : ℂ → ℝ) (q : ℕ) :
    HasSum (fun w : Turn ↦ charge F q w) ((∑ w ∈ nontrivial q, F w)/(q:ℝ)^4) := by
  apply (Subtype.val_injective.hasSum_iff (f:=charge F q) ?_).mpr (rows F q)
  intro w e
  rcases q.eq_zero_or_pos with rfl|h
  · simp [charge]
  have b : w ∉ nontrivial q := fun u ↦ e ⟨⟨w,(divisors h u).1⟩,rfl⟩
  simp [charge,b]

/-- Grouping the same angle at every multiple of its exact order introduces
the single factor ζ(4). -/
public theorem primitive_filter (u : ∀ w, 0 ≤ F w)
    (h : HasSum (fun q : ℕ ↦ (∑ w ∈ nontrivial q, F w)/(q:ℝ)^4) A) :
    HasSum (fun w : Turn ↦ weight w * F w.val) (A/fourth) := by
  let G := fun p : ℕ × Turn ↦ charge F p.1 p.2
  have e (q : ℕ) : ∑' w : Turn, G (q,w) = (∑ w ∈ nontrivial q, F w)/(q:ℝ)^4 :=
    (restricted_rows F q).tsum_eq
  have b : 0 ≤ G := fun p ↦ div_nonneg (by split; exact u _; exact le_rfl) (by positivity)
  have s : Summable G := by
    apply (summable_prod_of_nonneg b).mpr
    refine ⟨fun q ↦ (restricted_rows F q).summable,?_⟩
    simp_rw [e]
    exact h.summable
  have r : HasSum (fun p : Turn × ℕ ↦ G p.swap) A := by
    have l := s.prod_symm.hasSum
    have a : (∑' p : Turn × ℕ, G p.swap) = ∑' p, G p := (Equiv.prodComm _ _).tsum_eq G
    rw [a] at l
    rw [s.tsum_prod] at l
    simp_rw [e] at l
    rw [h.tsum_eq] at l
    exact l
  have l := r.prod_fiberwise (g:=fun w ↦ fourth * (weight w * F w.val)) (columns F)
  exact (l.div_const fourth).congr_fun fun w ↦ (mul_div_cancel_left₀ _ positive.ne').symm

end Affine

end
end MandelbrotArea.Periods.RadialSum
