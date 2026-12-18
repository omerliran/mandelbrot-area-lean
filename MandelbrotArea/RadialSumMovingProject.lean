module

public import MandelbrotArea.RadialSumMovingNewton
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
# A finite projected polynomial for two independent multipliers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Moving

open Susceptibility
open Lauricella (K)

open scoped Classical
open Polynomial
open Split (Pair flip)

variable {v ξ : ℂ}

@[expose] public def mark (ξ w v : ℂ) (u : Pair p) :=
  ξ * extended u.1.val w + (1-ξ) * extended u.2.val v

@[expose] public def moments (p : ℕ) (ξ w v : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1),
    ξ^i*(1-ξ)^(n-i) * power p i w * power p (n-i) v * (n.choose i:ℂ)

public theorem moments_eq
    (g : ∀ j : ℕ, power p j w = ∑ u : Node p, extended u.val w ^ j)
    (h : ∀ j : ℕ, power p j v = ∑ u : Node p, extended u.val v ^ j)
    (ξ : ℂ) (n : ℕ) :
    moments p ξ w v n = ∑ u : Pair p, mark ξ w v u ^ n := by
  symm
  simp only [moments,mark,add_pow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [g,h,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_pow,mul_pow]
  ring

@[expose] public def eliminant (p : ℕ) (ξ w v : ℂ) : ℂ[X] :=
  recover (moments p ξ w v) (Arithmetic.count p ^ 2)

public theorem eliminant_near (t : 0 < p) (a : ‖w‖ ≤ 1) (b : ‖v‖ ≤ 1) :
    ∀ᶠ z in 𝓝 w, ∀ ξ : ℂ, eliminant p ξ z v = monicPart (mark (p:=p) ξ z v) := by
  filter_upwards [near_power t a] with z g ξ
  rw [eliminant,← Split.degree,← Split.card_eq]
  exact recover_eq _ _ (moments_eq g (fun j ↦ power_eq t j b) ξ)

public theorem eliminant_eq (t : 0 < p) (a : ‖w‖ ≤ 1) (b : ‖v‖ ≤ 1) (ξ : ℂ) :
    eliminant p ξ w v = monicPart (mark (p:=p) ξ w v) :=
  (eliminant_near t a b).self_of_nhds ξ

public theorem degree (t : 0 < p) (a : ‖w‖ ≤ 1) (b : ‖v‖ ≤ 1) (ξ : ℂ) :
    (eliminant p ξ w v).natDegree = Arithmetic.count p ^ 2 := by
  rw [eliminant_eq t a b,size,Split.card_eq,Split.degree]

public theorem zeros (t : 0 < p) (a : ‖w‖ ≤ 1) (b : ‖v‖ ≤ 1) (ξ z : ℂ) :
    (eliminant p ξ w v).eval z = 0 ↔ ∃ u : Pair p, z = mark ξ w v u := by
  rw [eliminant_eq t a b,monicPart,Lagrange.eval_nodal,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,sub_eq_zero]

public lemma series_one (u : Node p) (a : ‖w‖ ≤ 1) :
    HasSum (fun k ↦ column k u * w^k) (extended u.val w) := by
  have y := series u.val 1 a
  simp only [pow_one] at y
  refine y.congr_fun fun k ↦ ?_
  rw [← coeff_congr (Tip.near_center u.val) k]
  rfl

public lemma flip_chart (u : Node p) (a : ‖w‖ ≤ 1) :
    extended (flip p u).val (conj w) = conj (extended u.val w) := by
  have b : ‖conj w‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have y := (series_one u a).map (starRingEnd ℂ) (by exact Complex.continuous_conj)
  refine (series_one (flip p u) b).unique (y.congr_fun fun k ↦ ?_)
  simp only [comp_apply,Split.flip_column,map_mul,map_pow]

@[expose] public def regular (p : ℕ) (w : ℂ) := Injective (mark (p:=p) Split.weight w (conj w))

public lemma real_iff (a : ‖w‖ ≤ 1) (h : regular p w) (u v : Node p) :
    (mark Split.weight w (conj w) (u,v)).im = 0 ↔ v = flip p u := by
  have d : conj (mark Split.weight w (conj w) (u,v)) =
      mark Split.weight w (conj w) (flip p v,flip p u) := by
    have b : ‖conj w‖ ≤ 1 := by rwa [RCLike.norm_conj]
    change conj (Split.project (extended u.val w) (extended v.val (conj w))) =
      Split.project (extended (flip p v).val w) (extended (flip p u).val (conj w))
    have e := flip_chart v b
    rw [starRingEnd_apply,starRingEnd_apply,star_star] at e
    rw [Split.reflect,e,flip_chart u a]
    rfl
  unfold regular at h
  rw [← Complex.conj_eq_iff_im,d,h.eq_iff]
  exact ⟨fun a ↦ (congrArg Prod.snd a).symm,by rintro rfl; rw [Split.flip_twice]⟩

@[expose] public def point (w : ℂ) (u : Node p) :=
  (mark Split.weight w (conj w) (u,flip p u)).re

public lemma point_eq (a : ‖w‖ ≤ 1) (h : regular p w) (u : Node p) :
    (point w u:ℂ) = mark Split.weight w (conj w) (u,flip p u) :=
  Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ((real_iff a h _ _).mpr rfl))

public lemma point_inj (a : ‖w‖ ≤ 1) (h : regular p w) : Injective (point (p:=p) w) := by
  intro u v e
  have t := congrArg Complex.ofReal e
  rw [point_eq a h,point_eq a h] at t
  exact congrArg Prod.fst (h t)

@[expose] public def select (p : ℕ) (w : ℂ) : Finset ℝ :=
  ((eliminant p Split.weight w (conj w)).roots.toFinset.filter (fun x ↦ x.im = 0)).image Complex.re

public theorem select_iff (t : 0 < p) (a : ‖w‖ ≤ 1) (h : regular p w) (x : ℝ) :
    x ∈ select p w ↔ ∃ u : Node p, x = point w u := by
  have b : ‖conj w‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have e : eliminant p Split.weight w (conj w) ≠ 0 := by
    rw [eliminant_eq t a b]; exact (monic _).ne_zero
  simp only [select,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,mem_roots e,
    IsRoot,zeros t a b]
  constructor
  · rintro ⟨y,⟨⟨⟨u,v⟩,rfl⟩,d⟩,rfl⟩
    rw [(real_iff a h _ _).mp d]
    exact ⟨_,rfl⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,⟨⟨(u,flip p u),rfl⟩,(real_iff a h _ _).mpr rfl⟩,rfl⟩

public theorem select_eq (t : 0 < p) (a : ‖w‖ ≤ 1) (h : regular p w) :
    select p w = Finset.univ.image (point (p:=p) w) := by
  ext x
  rw [select_iff t a h,Finset.mem_image]
  simp only [Finset.mem_univ,true_and,eq_comm (a:=x)]

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
