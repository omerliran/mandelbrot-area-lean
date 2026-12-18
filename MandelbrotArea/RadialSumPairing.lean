module

public import MandelbrotArea.RadialSumOrientation
public import MandelbrotArea.RadialSumChildren
public import MandelbrotArea.RadialSumPrimitive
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

/-!
# Pairing entrances and exits at the same binding point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

open Polynomial

public lemma opposite (h : Contact U V w k R) : velocity V 1 = -velocity U w := by
  rw [velocity,velocity,h.periods,Nat.cast_mul]
  linear_combination (period U : ℂ)^2 * h.scale

public lemma velocity_ne (h : Contact U V w k R) : velocity V 1 ≠ 0 := by
  rw [velocity,mul_one]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (period_pos _).ne')) h.nonzero

public theorem child_unique {S : ℂ → ℂ} {l : ℕ}
    (h : Contact U V w k R) (i : Contact U T w l S) : V = T :=
  (unique norm_one norm_one (h.root.symm.trans i.root)
    ((opposite h).trans (opposite i).symm) (velocity_ne h)).1

public theorem parent_unique {S : ℂ → ℂ} {l : ℕ}
    (h : Contact U V w k R) (i : Contact T V z l S) : U = T ∧ w = z := by
  have a := congrArg Neg.neg (opposite h)
  have b := congrArg Neg.neg (opposite i)
  rw [neg_neg] at a b
  exact unique h.unit i.unit (h.root.trans i.root.symm) (a.symm.trans b)
    (a ▸ neg_ne_zero.mpr (velocity_ne h))

public theorem satellite_unique {S : ℂ → ℂ} {l : ℕ}
    (h : Contact U V w k R) (i : Contact T V z l S) : U = T ∧ w = z ∧ k = l := by
  obtain ⟨a,b⟩ := parent_unique h i
  exact ⟨a,b,(IsPrimitiveRoot.iff_orderOf.mp h.primitive).symm.trans
    ((congrArg orderOf b).trans (IsPrimitiveRoot.iff_orderOf.mp i.primitive))⟩

public abbrev Mark := Σ _ : ℕ, ↑components × ℂ

@[expose] public def marked (n : ℕ) : Finset Mark :=
  n.divisors.sigma (fun p ↦ Collar.block p ×ˢ nthRootsFinset (n/p) (1:ℂ))

@[expose] public def site (x : Mark) := extended x.2.1 x.2.2
@[expose] public def speed (x : Mark) := velocity x.2.1 x.2.2

public lemma mem (h : 0 < n) : (⟨p,U,w⟩ : Mark) ∈ marked n ↔
    period U = p ∧ p ∣ n ∧ w^(n/p) = 1 := by
  rw [marked,Finset.mem_sigma,Finset.mem_product,Nat.mem_divisors,Collar.mem_block]
  simp only
  refine ⟨fun a ↦ ⟨a.2.1,a.1.1,?_⟩,fun a ↦ ⟨⟨a.2.1,h.ne'⟩,a.1,?_⟩⟩
  · exact (mem_nthRootsFinset (Nat.div_pos (Nat.le_of_dvd h a.1.1)
      (a.2.1 ▸ period_pos U)) _).mp a.2.2
  · exact (mem_nthRootsFinset (Nat.div_pos (Nat.le_of_dvd h a.2.1)
      (a.1 ▸ period_pos U)) _).mpr a.2.2

public lemma sphere (h : 0 < n) (e : (⟨p,U,w⟩ : Mark) ∈ marked n) : ‖w‖ = 1 := by
  obtain ⟨rfl,i,j⟩ := (mem h).mp e
  have v := Nat.div_pos (Nat.le_of_dvd h i) (period_pos U)
  have y := orderOf_dvd_of_pow_eq_one j
  exact (IsPrimitiveRoot.orderOf w).norm'_eq_one (Nat.pos_of_dvd_of_pos y v).ne'

public lemma same (h : 0 < n) {x y : Mark} (a : x ∈ marked n) (b : y ∈ marked n)
    (e : site x = site y) (v : speed x = speed y) (l : speed x ≠ 0) :
    x = y := by
  rcases x with ⟨p,U,w⟩
  rcases y with ⟨q,V,z⟩
  obtain ⟨rfl,rfl⟩ := unique (sphere h a) (sphere h b) e v l
  have t := ((mem h).mp a).1.symm.trans ((mem h).mp b).1
  subst q
  rfl

public lemma partner (h : 0 < n) (x : Mark) (a : x ∈ marked n) :
    ∃ y ∈ marked n, site y = site x ∧ speed y = -speed x ∧ (speed x = 0 → y = x) := by
  by_cases u : speed x = 0
  · exact ⟨x,a,rfl,by rw [u,neg_zero],fun _ ↦ rfl⟩
  rcases x with ⟨p,U,w⟩
  obtain ⟨rfl,b,j⟩ := (mem h).mp a
  by_cases s : w = 1
  · subst w
    obtain ⟨V,z,k,R,c⟩ := incoming U (right_ne_zero_of_mul u)
    refine ⟨⟨period V,V,z⟩,(mem h).mpr ⟨rfl,?_⟩,c.root,?_,fun g ↦ False.elim (u g)⟩
    · rw [c.periods] at b
      have t : period V ∣ n := dvd_trans (dvd_mul_right _ k) b
      exact ⟨t,(c.primitive.pow_eq_one_iff_dvd _).mpr ((Nat.dvd_div_iff_mul_dvd t).mpr b)⟩
    · change velocity V z = -velocity U 1
      rw [opposite c,neg_neg]
  · have y := orderOf_dvd_of_pow_eq_one j
    have p := Nat.div_pos (Nat.le_of_dvd h b) (period_pos U)
    have k : 1 < orderOf w :=
      lt_of_le_of_ne (Nat.pos_of_dvd_of_pos y p) (Ne.symm (mt orderOf_eq_one_iff.mp s))
    obtain ⟨V,R,_,c⟩ := all_satellites U (IsPrimitiveRoot.orderOf w) k
    exact ⟨⟨period V,V,1⟩,(mem h).mpr ⟨rfl,c.periods.symm ▸
      (Nat.dvd_div_iff_mul_dvd b).mp y,one_pow _⟩,c.root.symm,opposite c,fun g ↦ False.elim (u g)⟩

/-- The speed-weighted sum is zero even with an arbitrary test function. -/
public theorem cancel (h : 0 < n) (f : ℂ → ℂ) :
    ∑ x ∈ marked n, speed x * f (site x) = 0 := by
  choose g a b c d using partner h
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
    · apply same h (a _ (a x e)) e
      · rw [b,b]
      · rw [c,c,neg_neg]
      · rw [c,c,neg_neg]
        exact y

public theorem cancellation (h : 0 < n) (f : ℂ → ℂ) :
    ∑ p ∈ n.divisors, ∑ U ∈ Collar.block p, ∑ w ∈ nthRootsFinset (n/p) (1:ℂ),
      velocity U w * f (extended U w) = 0 := by
  have t := cancel h f
  simp only [marked,Finset.sum_sigma,Finset.sum_product,site,speed] at t
  exact t

public theorem sample_cancellation (h : 0 < n) :
    ∑ p ∈ n.divisors, (p:ℂ) * ∑ U ∈ Collar.block p, sample U (n/p) = 0 := by
  have y := cancellation h (fun z ↦ (π:ℂ) * conj z)
  apply mul_left_cancel₀ (show (n:ℂ) ≠ 0 by exact_mod_cast h.ne')
  rw [mul_zero,← y,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p e
  have b := (Nat.mem_divisors.mp e).1
  have d : 0 < p := Nat.pos_of_dvd_of_pos b h
  have j := Nat.div_pos (Nat.le_of_dvd h b) d
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro U u
  have i := Collar.mem_block.mp u
  rw [exact_sample U j,roots j,Finset.sum_div,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro w _
  have l : (n:ℂ) = ↑(n/p) * (p:ℂ) := by exact_mod_cast (Nat.div_mul_cancel b).symm
  have v : (↑(n/p):ℂ) ≠ 0 := by exact_mod_cast j.ne'
  rw [flux,velocity,i,l]
  field_simp

end
end MandelbrotArea.Periods.RadialSum
