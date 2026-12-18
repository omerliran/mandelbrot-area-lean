module

public import MandelbrotArea.RadialSumShift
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

/-!
# The unweighted total as a mean of weighted divisor sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public lemma multiples (n : ℕ) (p : 0 < d) :
    ((Finset.Icc 1 n).filter (d ∣ ·)).card = n/d := by
  have e : (Finset.Icc 1 (n/d)).card = n/d := by rw [Nat.card_Icc,Nat.add_sub_cancel]
  refine (Finset.card_bij (t:=Finset.Icc 1 (n/d)) (fun m _ ↦ m/d) ?_ ?_ ?_).trans e
  · intro m b
    obtain ⟨w,v⟩ := Finset.mem_filter.mp b
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp w
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd a v) p,
      (Nat.le_div_iff_mul_le p).mpr ((Nat.div_mul_cancel v).le.trans c)⟩
  · intro i a j b h
    exact (Nat.div_mul_cancel (Finset.mem_filter.mp a).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (Finset.mem_filter.mp b).2))
  · intro m b
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp b
    exact ⟨d*m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos p a,
      by rw [mul_comm];exact (Nat.le_div_iff_mul_le p).mp c⟩,Nat.dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left m p⟩

public lemma divisor_count (n : ℕ) (v : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 n, ∑ p ∈ m.divisors, v p) =
    ∑ p ∈ Finset.Icc 1 n, (↑(n/p):ℝ) * v p := by
  have t (m) (e : m ∈ Finset.Icc 1 n) :
      m.divisors = (Finset.Icc 1 n).filter (· ∣ m) := by
    ext i
    obtain ⟨a,c⟩ := Finset.mem_Icc.mp e
    have b : 0 < m := a
    rw [Nat.mem_divisors,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 b,(Nat.le_of_dvd b h.1).trans c⟩,h.1⟩,
      fun h ↦ ⟨h.2,b.ne'⟩⟩
  refine (Finset.sum_congr rfl (fun m e ↦ show (∑ p ∈ m.divisors, v p) =
    ∑ p ∈ Finset.Icc 1 n, if p ∣ m then v p else 0 by rw [t m e,Finset.sum_filter])).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p e ↦ ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    multiples _ (show 0 < p from (Finset.mem_Icc.mp e).1)]

@[expose] public def share (n p : ℕ) := (↑(n/p):ℝ) * p / n

public lemma share_bounds (n p : ℕ) : share n p ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨by unfold share; positivity,?_⟩
  rcases n.eq_zero_or_pos with rfl|v
  · simp [share]
  · rw [share,div_le_one (by exact_mod_cast v)]
    exact_mod_cast Nat.div_mul_le_self n p

public lemma share_limit (v : 0 < p) : Tendsto (fun n ↦ share n p) atTop (𝓝 1) := by
  have l : Tendsto (fun n : ℕ ↦ (p:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have a := l.const_sub 1
  rw [sub_zero] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ (share_bounds n p).2)
  filter_upwards [eventually_gt_atTop 0] with n h
  rw [share,sub_le_iff_le_add,← add_div,one_le_div (by exact_mod_cast h)]
  exact_mod_cast (show n ≤ n/p*p+p by
    rw [mul_comm]
    exact (Nat.div_add_mod n p).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt n v).le _))

public lemma share_total (n : ℕ) :
    (∑' p, share n p * area p) = (∑ m ∈ Finset.Icc 1 n, weighted m) / n := by
  rw [tsum_eq_sum (s:=Finset.Icc 1 n)]
  · unfold weighted
    rw [divisor_count n (fun p ↦ (p:ℝ) * area p),Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ ↦ by unfold share;ring
  · intro p e
    rcases p.eq_zero_or_pos with rfl|v
    · simp [share]
    · have h : n < p := lt_of_not_ge (fun l ↦ e (Finset.mem_Icc.mpr ⟨v,l⟩))
      simp [share,Nat.div_eq_of_lt h]

public theorem mean :
    Tendsto (fun n : ℕ ↦ (∑ m ∈ Finset.Icc 1 n, weighted m) / n)
      atTop (𝓝 (volume.real attracting)) := by
  have a : Tendsto (fun n : ℕ ↦ ∑' p, share n p * area p) atTop (𝓝 (∑' p, area p)) := by
    refine tendsto_tsum_of_dominated_convergence area_sum (fun p ↦ ?_)
      (Eventually.of_forall fun n p ↦ ?_)
    · rcases p.eq_zero_or_pos with rfl|v
      · simp [area,layer_zero]
      · simpa only [one_mul] using (share_limit v).mul_const (area p)
    · rw [Real.norm_of_nonneg (mul_nonneg (share_bounds n p).1 (area_nonneg p))]
      exact mul_le_of_le_one_left (area_nonneg p) (share_bounds n p).2
  simp_rw [share_total] at a
  rw [attracting,← Grid.sum_area]
  exact a

end
end MandelbrotArea.Periods.RadialSum
