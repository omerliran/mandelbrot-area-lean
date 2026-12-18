module

public import MandelbrotArea.RadialSumTrace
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
# Velocity cancellation at exact contact order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Polynomial

@[expose] public def level (x : Mark) := x.1 * orderOf x.2.2

@[expose] public def minimal (n : ℕ) := (marked n).filter fun x ↦ level x = n

public lemma minimal_mem (h : 0 < n) : (⟨p,U,w⟩ : Mark) ∈ minimal n ↔
    period U = p ∧ p * orderOf w = n := by
  rw [minimal,Finset.mem_filter,mem h]
  refine ⟨fun a ↦ ⟨a.1.1,a.2⟩,fun a ↦ ⟨⟨a.1,?_,?_⟩,a.2⟩⟩
  · rw [← a.2]
    exact dvd_mul_right _ _
  · rw [← a.2,Nat.mul_div_cancel_left _ (a.1 ▸ period_pos U)]
    exact pow_orderOf_eq_one _

public lemma partner_minimal (h : 0 < n) (x : Mark) (a : x ∈ minimal n) :
    ∃ y ∈ minimal n, site y = site x ∧ speed y = -speed x ∧ (speed x = 0 → y = x) := by
  by_cases u : speed x = 0
  · exact ⟨x,a,rfl,by rw [u,neg_zero],fun _ ↦ rfl⟩
  rcases x with ⟨p,U,w⟩
  obtain ⟨rfl,b⟩ := (minimal_mem h).mp a
  by_cases s : w = 1
  · subst w
    obtain ⟨V,z,k,R,c⟩ := incoming U (right_ne_zero_of_mul u)
    refine ⟨⟨period V,V,z⟩,(minimal_mem h).mpr ⟨rfl,?_⟩,c.root,?_,fun g ↦ False.elim (u g)⟩
    · rw [orderOf_one,mul_one] at b
      rw [IsPrimitiveRoot.iff_orderOf.mp c.primitive,← c.periods,b]
    · change velocity V z = -velocity U 1
      rw [opposite c,neg_neg]
  · have r : 0 < orderOf w := Nat.pos_of_dvd_of_pos
      (b ▸ dvd_mul_left (orderOf w) (period U)) h
    have k : 1 < orderOf w := lt_of_le_of_ne r (Ne.symm (mt orderOf_eq_one_iff.mp s))
    obtain ⟨V,R,_,c⟩ := all_satellites U (IsPrimitiveRoot.orderOf w) k
    refine ⟨⟨period V,V,1⟩,(minimal_mem h).mpr ⟨rfl,?_⟩,c.root.symm,opposite c,
      fun g ↦ False.elim (u g)⟩
    rw [orderOf_one,mul_one,c.periods,b]

/-- Exact contact pairs give cancellation before summing over divisors. -/
public theorem cancel_order (h : 0 < n) (f : ℂ → ℂ) :
    ∑ x ∈ minimal n, speed x * f (site x) = 0 := by
  choose g a b c d using partner_minimal h
  refine Finset.sum_involution g ?_ ?_ a ?_
  · intro x e
    rw [c x e,b x e,neg_mul,add_neg_cancel]
  · intro x e k i
    have y := c x e
    rw [i] at y
    have v : speed x = 0 := by linear_combination (1/2:ℂ) * y
    exact k (by rw [v,zero_mul])
  · intro x e
    by_cases y : speed x = 0
    · exact (d _ (a x e) (by rw [c,y,neg_zero])).trans (d x e y)
    · apply same h (Finset.mem_filter.mp (a _ (a x e))).1 (Finset.mem_filter.mp e).1
      · rw [b,b]
      · rw [c,c,neg_neg]
      · rw [c,c,neg_neg]
        exact y

public theorem cancel_minimal (h : 0 < n) (f : ℂ → ℂ) :
    ∑ p ∈ n.divisors, ∑ U ∈ Collar.block p, ∑ w ∈ nthRootsFinset (n/p) (1:ℂ),
      (if p * orderOf w = n then velocity U w * f (extended U w) else 0) = 0 := by
  have t := cancel_order h f
  rw [minimal,Finset.sum_filter] at t
  simp only [marked,Finset.sum_sigma,Finset.sum_product,site,speed,
    level] at t
  exact t

@[expose] public def exits (p q : ℕ) := ∑ w ∈ nontrivial q with orderOf w = q, trace p w

public lemma block_trace (h : 0 < n) (v : p ∣ n) :
    (∑ U ∈ Collar.block p, ∑ w ∈ nthRootsFinset (n/p) (1:ℂ),
      if p * orderOf w = n then velocity U w * ((π:ℂ) * conj (extended U w)) else 0) =
    (if p = n then (p:ℂ)^2 * shell p 1 else 0) + (π:ℂ) * ((p:ℂ)^2 * exits p (n/p)) := by
  have a := Nat.pos_of_dvd_of_pos v h
  have b := Nat.div_pos (Nat.le_of_dvd h v) a
  have u : (1:ℂ) ∈ nthRootsFinset (n/p) 1 := (mem_nthRootsFinset b _).mpr (one_pow _)
  have y (w : ℂ) : (∑ U ∈ Collar.block p, velocity U w * ((π:ℂ) * conj (extended U w))) =
      (p:ℂ)^2 * ∑ U ∈ Collar.block p, flux (extended U) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro U e
    rw [velocity,Collar.mem_block.mp e,flux]
    ring
  rw [Finset.sum_comm,← Finset.add_sum_erase _ _ u]
  congr 1
  · rw [orderOf_one,mul_one,Finset.sum_ite_irrel,Finset.sum_const_zero,y,shell]
    simp only [sample_one,flux,rootFlux,mul_one]
  · rw [exits,Finset.sum_filter,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro w e
    have t : p * orderOf w = n ↔ orderOf w = n/p := by
      rw [Nat.eq_div_iff_mul_eq_left a.ne' v,Nat.mul_comm (orderOf w),eq_comm (a:=n)]
    rw [Finset.sum_ite_irrel,Finset.sum_const_zero,y]
    by_cases r : orderOf w = n/p
    · rw [ite_eq_left (t.mpr r),ite_eq_left r,← trace_eq (IsPrimitiveRoot.orderOf w) (divisors b e).1 a]
      ring
    · rw [ite_eq_right (mt t.mp r),ite_eq_right r,mul_zero,mul_zero]

/-- Exact replacement for the singular multiplier-one data. -/
@[expose] public def entrances (n : ℕ) :=
  -(∑ p ∈ n.divisors, (p:ℂ)^2 * exits p (n/p)) / (n:ℂ)^2

public theorem shell_one (h : 0 < n) : shell n 1 = (π:ℂ) * entrances n := by
  have w := cancel_minimal h (fun c ↦ (π:ℂ) * conj c)
  rw [Finset.sum_congr rfl (fun p e ↦ block_trace h (Nat.mem_divisors.mp e).1),
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',ite_eq_left
      (Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩)] at w
  rw [entrances,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (by exact_mod_cast h.ne'))]
  linear_combination w

/-- Finite algebraic formula requiring only cycle data with nontrivial multiplier. -/
@[expose] public def raw (p q : ℕ) := (entrances p + outgoing p q) / (q:ℂ)

public theorem shell_raw (a : 0 < p) (b : 0 < q) : shell p q = (π:ℂ) * raw p q := by
  have h := split_shell a b
  rw [shell_one a] at h
  rw [raw,← mul_div_assoc,eq_div_iff (by exact_mod_cast b.ne')]
  linear_combination h

end
end MandelbrotArea.Periods.RadialSum
