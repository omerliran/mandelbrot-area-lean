module

public import MandelbrotArea.RadialSumBudget
public import MandelbrotArea.RadialSumMean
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
# Simultaneous control of the prime shifts through a finite range
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

@[expose] public def rowCharge (m : ℕ) (r : ℝ) :=
  ∑ p ∈ m.divisors, (p:ℝ) * ((Collar.block p).card * loss r)

@[expose] public def totalCharge (n : ℕ) (r : ℝ) :=
  ∑ m ∈ Finset.Icc 1 n, rowCharge m r

/-- Only low-period extension widths and the prime enter these conditions. -/
public structure Ready (n q : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  extendsTo : ∀ m ≤ n, ∀ U ∈ Collar.block m, Collar U r
  prime : q.Prime
  later : n < q
  cost : totalCharge n r ≤ shrink r ^ q

public theorem available (n : ℕ) : ∃ q, ∃ a : ℚ, Ready n q a := by
  classical
  let S := (Finset.range (n+1)).biUnion Collar.block
  obtain ⟨r,p,_,h⟩ := Collar.simultaneous S
  obtain ⟨a,u,v⟩ := exists_rat_btwn p
  have t : 1 < shrink a := lt_add_of_pos_right _ (half_pos u)
  obtain ⟨M,b⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt t).eventually (eventually_ge_atTop (totalCharge n a)))
  obtain ⟨q,d,y⟩ := Nat.exists_infinite_primes (M+n+1)
  refine ⟨q,a,u,?_,y,by omega,b q (by omega)⟩
  intro m e U k
  exact (h U (Finset.mem_biUnion.mpr
    ⟨m,Finset.mem_range.mpr (Nat.lt_succ_of_le e),k⟩)).smaller u v.le

public lemma row_error (e : Ready n q r) (u : m ∈ Finset.Icc 1 n) :
    ‖high m q - (weighted m : ℂ)‖ * shrink r ^ q ≤ rowCharge m r := by
  obtain ⟨p,b⟩ := Finset.mem_Icc.mp u
  have v : 1 < shrink r := lt_add_of_pos_right _ (half_pos e.pos)
  have a := zero_lt_one.trans v
  rw [shift e.prime (lt_of_le_of_lt b e.later) p,weighted,Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_pos a q).le).trans ?_
  rw [Finset.sum_mul,rowCharge]
  refine Finset.sum_le_sum fun d i ↦ ?_
  have h := (Nat.mem_divisors.mp i).1
  have y := Nat.le_of_dvd p h
  have k := Nat.div_pos y (Nat.pos_of_dvd_of_pos h p)
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,← mul_sub,norm_mul,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  refine le_trans ?_ (estimate_shell (e.extendsTo d (y.trans b)) (Nat.mul_pos e.prime.pos k))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ v.le (Nat.le_mul_of_pos_right q k)) (norm_nonneg _)

@[expose] public def readout (n q : ℕ) :=
  (∑ m ∈ Finset.Icc 1 n, high m q) / (n:ℂ)

@[expose] public def target (n : ℕ) :=
  ((∑ m ∈ Finset.Icc 1 n, weighted m) / n : ℝ)

public theorem readout_error (e : Ready n q r) :
    dist (target n : ℂ) (readout n q) ≤ 1 / (n:ℝ) := by
  have v : 1 < shrink r := lt_add_of_pos_right _ (half_pos e.pos)
  have a := pow_pos (zero_lt_one.trans v) q
  rw [dist_comm,dist_eq_norm,readout,target,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_sum,← sub_div,← Finset.sum_sub_distrib,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ a
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) a.le).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum fun _ h ↦ row_error e h).trans e.cost

public theorem readout_limit {Q : ℕ → ℕ} (b : ∀ n, ∃ r, Ready n (Q n) r) :
    Tendsto (fun n ↦ readout n (Q n)) atTop (𝓝 (volume.real attracting:ℂ)) := by
  have l : Tendsto (fun n ↦ (target n:ℂ)) atTop (𝓝 (volume.real attracting:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp mean
  apply l.congr_dist
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ readout_error (b n).choose_spec)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

public theorem unweighted {Q : ℕ → ℕ} (b : ∀ n, ∃ r, Ready n (Q n) r) :
    Tendsto (fun n ↦ -2 * readout n (Q n)) atTop
      (𝓝 (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w)) := by
  have e := moment_zero
  simp only [moment,pow_zero,one_mul] at e
  rw [e]
  exact (readout_limit b).const_mul _

end
end MandelbrotArea.Periods.RadialSum
