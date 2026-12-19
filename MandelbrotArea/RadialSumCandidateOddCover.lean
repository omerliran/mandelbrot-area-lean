module

public import MandelbrotArea.RadialSumCandidateOddWeights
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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Order filters from the power covering of the circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Parity

open MandelbrotArea.Periods.RadialSum.Affine

open Polynomial

/-- Keep orders divisible by `d`. Division by zero automatically excludes
all points off the torsion subgroup. -/
@[expose] public def atom (d : ℕ) (w : ℂ) :=
  if d ∣ orderOf w then 1/(orderOf w:ℝ)^4 else 0

@[expose] public def kernelMass (d : ℕ) := ∑' w : ℂ, atom d w

public theorem all : HasSum (atom 1) (apery/fourth) := by
  let G := fun w : ℂ ↦ atom 1 w - if w = 1 then 1 else 0
  have g : HasSum G Affine.factor := by
    have t (w : ℂ) (e : w ∉ range (@Subtype.val ℂ Turn)) : G w = 0 := by
      have s : ¬1 < orderOf w := fun v ↦ e ⟨⟨w,v⟩,rfl⟩
      by_cases p : w = 1
      · simp [G,p,atom]
      have q : orderOf w ≠ 1 := mt orderOf_eq_one_iff.mp p
      have h : orderOf w = 0 := by omega
      simp [G,p,h,atom]
    refine (Subtype.val_injective.hasSum_iff t).mp (weights.congr_fun ?_)
    intro w
    have p : w.val ≠ 1 := mt orderOf_eq_one_iff.mpr (ne_of_gt w.property)
    simp [Function.comp_apply,G,atom,p,Affine.weight]
  have e : apery/fourth = Affine.factor + 1 := by
    unfold Affine.factor
    have t := Affine.positive
    field_simp
    ring
  rw [e]
  exact (g.add (hasSum_ite_eq (1:ℂ) (1:ℝ))).congr_fun fun w ↦ (sub_add_cancel _ _).symm

public theorem mass_one : kernelMass 1 = apery/fourth := all.tsum_eq
public lemma atom_nonneg (d : ℕ) (w : ℂ) : 0 ≤ atom d w := by unfold atom; split <;> positivity

public theorem mass (d : ℕ) : HasSum (atom d) (kernelMass d) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (atom_nonneg d) ?_ all.summable
  intro w
  simp only [atom,one_dvd,ite_true]
  split <;> simp

private lemma power_count (hp : 0 < p) (hz : z ≠ 0) :
    (nthRootsFinset p z).card = p := by
  obtain ⟨u,s⟩ := IsAlgClosed.exists_pow_nat_eq z hp
  have t : u ≠ 0 := by rintro rfl; rw [zero_pow hp.ne'] at s; exact hz s.symm
  refine Eq.trans (b:=(nthRootsFinset p (1:ℂ)).card) ?_ (primitive hp).card_nthRootsFinset
  refine Finset.card_bij (fun a _ ↦ a/u) ?_ ?_ ?_
  · intro a h
    rw [mem_nthRootsFinset hp,div_pow,s,(mem_nthRootsFinset hp _).mp h,div_self hz]
  · exact fun _ _ _ _ e ↦ (div_left_inj' t).mp e
  · intro a h
    exact ⟨a*u,(mem_nthRootsFinset hp _).mpr (by
      rw [mul_pow,(mem_nthRootsFinset hp _).mp h,s,one_mul]),mul_div_cancel_right₀ _ t⟩

public theorem push (hp : 0 < p) (d : ℕ) (z : ℂ) :
    (∑' w : ((fun y : ℂ ↦ y^p) ⁻¹' {z}), atom d (w.val^p)) = (p:ℝ)*atom d z := by
  have e (w : ((fun y : ℂ ↦ y^p) ⁻¹' {z})) : atom d (w.val^p) = atom d z := by
    rw [show w.val^p = z from w.property]
  simp_rw [e]
  by_cases t : z = 0
  · simp [t,atom,orderOf_zero]
  have s : ((fun y : ℂ ↦ y^p) ⁻¹' {z}) = ↑(nthRootsFinset p z) := by
    ext x
    exact (mem_nthRootsFinset hp z).symm
  rw [s,tsum_fintype,Finset.sum_const,Finset.card_univ]
  simp [power_count hp t]

public theorem lift (hp : Nat.Prime p) (d : ℕ) (w : ℂ) :
    atom d (w^p) = if p ∣ d then (p:ℝ)^4*atom (p*d) w else
      atom d w + ((p:ℝ)^4-1)*atom (p*d) w := by
  let q := orderOf w
  have nz : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : p ∣ q
  · have f : atom d (w^p) = (p:ℝ)^4*atom (p*d) w := by
      unfold atom
      simp only [orderOf_pow' w hp.ne_zero,show orderOf w = q from rfl,Nat.gcd_eq_right h,Nat.dvd_div_iff_mul_dvd h]
      split
      · rw [Nat.cast_div h nz,div_pow,div_div_eq_mul_div]
        ring
      · simp
    rw [f]
    split
    · rfl
    next u =>
      have e : p*d ∣ q ↔ d ∣ q :=
        ⟨fun t ↦ dvd_trans (dvd_mul_left _ _) t,
        fun t ↦ (hp.coprime_iff_not_dvd.mpr u).mul_dvd_of_dvd_of_dvd h t⟩
      have t : atom d w = atom (p*d) w := by simp only [atom,show orderOf w = q from rfl,e]
      rw [t]
      ring
  · have e : ¬p*d ∣ q := fun g ↦ h (dvd_trans (dvd_mul_right _ _) g)
    have t : atom (p*d) w = 0 := ite_eq_right e
    have u : atom d (w^p) = atom d w := by
      unfold atom
      rw [orderOf_pow' w hp.ne_zero,(hp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one,Nat.div_one]
    rw [u,t]
    split
    next a => rw [mul_zero]; exact ite_eq_right (fun g ↦ h (dvd_trans a g))
    · ring

public theorem mass_mult (hp : Nat.Prime p) (d : ℕ) :
    kernelMass (p*d) = if p ∣ d then kernelMass d / (p:ℝ)^3 else
      kernelMass d / ((p:ℝ)^3+(p:ℝ)^2+p+1) := by
  let X := fun w : ℂ ↦ atom d (w^p)
  have t (a : ℝ) (h : HasSum X a) : a = (p:ℝ)*kernelMass d := by
    have k := h.tsum_fiberwise (fun w : ℂ ↦ w^p)
    change HasSum (fun z ↦ ∑' w : ((fun y : ℂ ↦ y^p) ⁻¹' {z}), atom d (w.val^p)) a at k
    simp_rw [push hp.pos] at k
    exact k.unique ((mass d).mul_left (p:ℝ))
  have j : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  split
  next s =>
    have u := t _ (((mass (p*d)).mul_left ((p:ℝ)^4)).congr_fun
      (fun w ↦ by unfold X; rw [lift hp,ite_eq_left s]))
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (by positivity : (p:ℝ) ≠ 0)
    linear_combination u
  next s =>
    have u := t _ (((mass d).add ((mass (p*d)).mul_left ((p:ℝ)^4-1))).congr_fun
      (fun w ↦ by unfold X; rw [lift hp,ite_eq_right s]))
    rw [eq_div_iff (by positivity)]
    apply mul_left_cancel₀ (sub_ne_zero.mpr j.ne')
    linear_combination u

public theorem mass_le (hd : 0 < d) :
    kernelMass d ≤ kernelMass 1 / (d:ℝ)^3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases e : d = 1
    · simp [e]
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨k,rfl⟩ := h
    have t : 0 < k := Nat.pos_of_mul_pos_left hd
    have u := ih k (lt_mul_of_one_lt_left t hp.one_lt) t
    have r : 0 ≤ kernelMass k := (mass k).nonneg (atom_nonneg k)
    rw [mass_mult hp,Nat.cast_mul,mul_pow,mul_comm ((p:ℝ)^3),div_mul_eq_div_div]
    split
    · exact div_le_div_of_nonneg_right u (by positivity)
    · exact div_le_div₀ (r.trans u) u (by have := hp.pos; positivity) (by
        linarith [sq_nonneg (p:ℝ),Nat.cast_nonneg (α:=ℝ) p])

@[expose] public def excluded (d : ℕ) := Affine.factor - kernelMass d

public theorem excluded_total (hd : 1 < d) : HasSum (turn d) (excluded d) := by
  let g := fun w : ℂ ↦ atom 1 w - atom d w - if w = 1 then 1 else 0
  have v : ∀ w ∉ range (@Subtype.val ℂ Turn), g w = 0 := by
    intro w e
    have s : ¬1 < orderOf w := fun t ↦ e ⟨⟨w,t⟩,rfl⟩
    by_cases p : w = 1
    · have u : ¬d ∣ 1 := fun r ↦ hd.not_ge (Nat.le_of_dvd one_pos r)
      simp [g,p,atom,u]
    have q : orderOf w ≠ 1 := mt orderOf_eq_one_iff.mp p
    have h : orderOf w = 0 := by omega
    simp [g,p,h,atom]
  have e : excluded d = apery/fourth-kernelMass d-1 := by
    unfold excluded Affine.factor
    have t := Affine.positive
    field_simp
    ring
  rw [e]
  have s : HasSum g _ := (all.sub (mass d)).sub (hasSum_ite_eq (1:ℂ) (1:ℝ))
  refine ((Subtype.val_injective.hasSum_iff v).mpr s).congr_fun fun w ↦ ?_
  have p : w.val ≠ 1 := mt orderOf_eq_one_iff.mpr (ne_of_gt w.property)
  by_cases z : d ∣ orderOf w.val <;> simp [Function.comp_apply,g,atom,p,z,turn,Affine.weight]

public theorem excluded_two : excluded 2 = oddWeight :=
  (excluded_total (by decide : 1 < 2)).unique
    (odd_total.congr_fun fun w ↦ by simp [turn,← even_iff_two_dvd,← Nat.not_even_iff_odd])

end Candidate.Parity

end
end MandelbrotArea.Periods.RadialSum
