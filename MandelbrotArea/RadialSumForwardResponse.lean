module

public import MandelbrotArea.RadialSumForwardHead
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
# Summing the deformed projection on the first inverse power outside the gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Forward

open Susceptibility
open Lauricella (K)

open Rotation Deform

@[expose] public def main (q : ℕ) : ℂ :=
  4^q * (q:ℂ)^4 + scaleAt q^q * combined (q-1) q 1

public lemma source (e : 0 < d) (k q : ℕ) :
    (if k=1 then (if d=1 then scaleAt q^q * combined (q-1) q 1 else 0) else 0) +
        residual q d k =
      scaleAt q ^ (q*d*k) * k * combined (q-1) (q*d) k := by
  rw [residual]
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simp
  by_cases a : 1 < d*k
  · rw [ite_eq_left a]
    by_cases y : k=1
    · rw [y,mul_one] at a
      rw [ite_eq_left y,ite_eq_right a.ne',zero_add]
    rw [ite_eq_right y,zero_add]
  have v : d=1 := by have := Nat.le_mul_of_pos_right d h; omega
  rw [v,show k=1 by rw [v,one_mul] at a; omega]
  simp

public theorem one_row (t : q.Prime) (e : 0 < d) :
    Deform.moment (q*d) (inverseMoment (q-1)) (Deform.radius q) 1 =
      Rotation.scale (q-1) * ((if d=1 then (Rotation.weight q:ℂ) * main q else 0)
       + Rotation.weight (q*d) * residue q d) := by
  have y := Deform.group_sum (q-1) (q*d) (radius_inside t.pos) (norm_one (α:=ℂ))
  have h := ((hasSum_ite_eq 1 (if d=1 then scaleAt q^q * combined (q-1) q 1 else 0)).add
    (residual_sum t e)).mul_left ((Rotation.weight (q*d):ℂ)*Rotation.scale (q-1))
  have b := y.unique (h.congr_fun fun k ↦ by rw [source e k q]; rfl)
  change _ - Deform.boundary (q-1) (q*d) (scaleAt q) = _ at b
  rw [polar_eq t e] at b
  rw [sub_eq_iff_eq_add.mp b,main]
  by_cases f : d=1
  · simp only [f,mul_one,ite_true]
    ring
  simp only [ite_eq_right f]
  ring

@[expose] public def correction (q : ℕ) :=
  ∑ d ∈ Finset.Icc 1 q, (Rotation.weight (q*d):ℂ)*residue q d

public theorem correction_bound (t : q.Prime) :
    ‖correction q‖ ≤ (q:ℝ) * (2 * price q) := by
  have h (d : ℕ) (e : d ∈ Finset.Icc 1 q) :
      ‖(Rotation.weight (q*d):ℂ)*residue q d‖ ≤ 2 * price q := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Rotation.weight_pos _).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Rotation.weight_bound _)).trans
      (residue_bound t (Finset.mem_Icc.mp e).1)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum h)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

public theorem sum_rows (t : q.Prime) :
    (∑' n, channelAt q n (inverseMoment (q-1))) =
      Rotation.scale (q-1) * ((Rotation.weight q:ℂ) * main q + correction q) := by
  have p := t.pos
  rw [tsum_eq_sum (s:=(Finset.Icc 1 q).image (q * ·))]
  · rw [Finset.sum_image (fun _ _ _ _ e ↦ Nat.mul_left_cancel p e)]
    have e (d : ℕ) (u : d ∈ Finset.Icc 1 q) :
        channelAt q (q*d) (inverseMoment (q-1)) =
          Rotation.scale (q-1) * ((if d=1 then (Rotation.weight q:ℂ)*main q else 0)
            + Rotation.weight (q*d) * residue q d) := by
      rw [channelAt,ite_eq_left (dvd_mul_right _ _),one_row t (Finset.mem_Icc.mp u).1]
    rw [Finset.sum_congr rfl e,←Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_ite_eq',ite_eq_left (Finset.mem_Icc.mpr ⟨le_refl _,p⟩),correction]
  intro n e
  rw [channelAt]
  split
  next d =>
    rcases Nat.eq_zero_or_pos n with rfl|b
    · simp [Deform.moment]
    apply sharp_support (radius_inside p) norm_one
    rw [Nat.sub_add_cancel p,sq]
    by_contra! y
    have l := Nat.div_pos (Nat.le_of_dvd b d) p
    exact e (Finset.mem_image.mpr ⟨n/q,Finset.mem_Icc.mpr
      ⟨l,Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_div_cancel' d]) p⟩,Nat.mul_div_cancel' d⟩)
  rfl

public theorem exact_response (t : q.Prime) :
    Deform.test q (inverseMoment (q-1)) =
      -(30/(π:ℂ)) * q * ((Rotation.weight q:ℂ) * main q + correction q) := by
  rw [Deform.test,sum_rows t,Rotation.scale,
    show (↑(q-1):ℂ)+1=q by exact_mod_cast Nat.sub_add_cancel t.pos]
  have b : (q:ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have h : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end TracePair.Forward

end
end MandelbrotArea.Periods.RadialSum
