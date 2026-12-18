module

public import MandelbrotArea.RadialSumMarked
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
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Boundary traces using polynomial mark equations alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

public lemma marks_finite (h : IsPrimitiveRoot w q) (a : 1 < q) (b : 0 < p) :
    (points p w).Finite := by
  obtain ⟨F,_,_,l⟩ := labeling h a b
  apply ((Collar.block p ×ˢ Finset.range p).finite_toSet.image
      (fun y ↦ F y.1 y.2)).subset
  intro y e
  obtain ⟨U,u,i,d,v⟩ := l _ e
  exact ⟨(U,i),Finset.mem_product.mpr ⟨u,Finset.mem_range.mpr d⟩,v⟩

public theorem count_marks (h : IsPrimitiveRoot w q) (a : 1 < q) (b : 0 < p)
    (Y : ℂ × ℂ → ℂ) (Z : ↑components → ℂ)
    (d : ∀ x U, Realizes p w x U → Y x = Z U) :
    (∑ᶠ x ∈ points p w, Y x) = (p:ℂ) * ∑ U ∈ Collar.block p, Z U := by
  obtain ⟨F,e,i,l⟩ := labeling h a b
  have u := marks_finite h a b
  rw [finsum_mem_eq_finite_toFinset_sum _ u]
  have y : (∑ x ∈ Collar.block p ×ˢ Finset.range p, Z x.1) = (p:ℂ) * ∑ U ∈ Collar.block p, Z U := by
    rw [Finset.sum_product,Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  rw [← y]
  symm
  refine Finset.sum_bij (fun x _ ↦ F x.1 x.2) ?_ ?_ ?_ ?_
  · intro x k
    obtain ⟨v,g⟩ := Finset.mem_product.mp k
    have t := e _ v _ (Finset.mem_range.mp g)
    exact u.mem_toFinset.mpr ⟨t.exact,t.weight⟩
  · rintro ⟨U,n⟩ k ⟨V,m⟩ k' r
    obtain ⟨v,g⟩ := Finset.mem_product.mp k
    obtain ⟨v',g'⟩ := Finset.mem_product.mp k'
    have j := e U v n (Finset.mem_range.mp g)
    change F U n = F V m at r
    rw [r] at j
    have s := j.single (e V v' m (Finset.mem_range.mp g'))
    subst V
    exact Prod.ext rfl (i U v n (Finset.mem_range.mp g) m (Finset.mem_range.mp g') r)
  · intro x k
    obtain ⟨U,t,n,m,r⟩ := l _ (u.mem_toFinset.mp k)
    exact ⟨(U,n),Finset.mem_product.mpr ⟨t,Finset.mem_range.mpr m⟩,r⟩
  · intro x k
    obtain ⟨v,g⟩ := Finset.mem_product.mp k
    exact (d _ _ (e _ v _ (Finset.mem_range.mp g))).symm

@[expose] public def trace (p : ℕ) (w : ℂ) :=
  (∑ᶠ x ∈ points p w, w * rate x.1 x.2 p * conj x.1) / (p:ℂ)

public theorem trace_eq (h : IsPrimitiveRoot w q) (a : 1 < q) (b : 0 < p) :
    (π:ℂ) * trace p w = ∑ U ∈ Collar.block p, flux (extended U) w := by
  have t := count_marks h a b (fun x ↦ w * rate x.1 x.2 p * conj x.1)
    (fun U ↦ w * deriv (extended U) w * conj (extended U w))
    (fun x U y ↦ by rw [y.value,y.slope.2])
  rw [trace,t,mul_div_cancel_left₀ _ (by exact_mod_cast b.ne'),Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [flux]
  ring

@[expose] public def outgoing (p q : ℕ) := ∑ w ∈ nontrivial q, trace p w

public theorem split_shell (a : 0 < p) (b : 0 < q) :
    (q:ℂ) * shell p q = shell p 1 + (π:ℂ) * outgoing p q := by
  have l (U : ↑components) :
      (q:ℂ) * sample U q = sample U 1 + ∑ w ∈ nontrivial q, flux (extended U) w := by
    rw [exact_sample U b,roots b,mul_div_cancel₀ _ (by exact_mod_cast b.ne')]
    have u : (1:ℂ) ∈ Polynomial.nthRootsFinset q 1 :=
      (Polynomial.mem_nthRootsFinset b _).mpr (one_pow q)
    rw [← Finset.add_sum_erase _ _ u,sample_one]
    simp only [flux,rootFlux,mul_one]
    rfl
  rw [shell,shell,Finset.mul_sum]
  simp_rw [l]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=Collar.block p)
    (t:=nontrivial q),outgoing,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun w v ↦
    (trace_eq (IsPrimitiveRoot.orderOf w) (divisors b v).1 a).symm))

end
end MandelbrotArea.Periods.RadialSum
