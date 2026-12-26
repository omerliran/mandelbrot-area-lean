module

public import MandelbrotArea.PrimaryLiftMarked
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a square with fixed zero set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval
/-- Lift a homotopy through squaring when its zero set stays fixed. -/
public theorem lift_fixed_zeros {A : Type} [TopologicalSpace A]
    (F : I × A → ℂ) (t : Continuous F) (g : C(A,ℂ))
    (s : ∀ u, F (0,u) = g u ^ 2)
    (k : ∀ z : I × A, F z = 0 ↔ g z.2 = 0) :
    ∃ H : I × A → ℂ, Continuous H ∧ (∀ z, H z ^ 2 = F z) ∧ ∀ u, H (0,u) = g u := by
  let D := {u : A | g u ≠ 0}
  let B : Set (I × A) := Prod.snd ⁻¹' D
  have op : IsOpen B := (isOpen_ne_fun g.continuous continuous_const).preimage continuous_snd
  let cov := isCoveringMap_npow 2 (𝕜:=ℂ) (by norm_num)
  have ne (z : I × D) : F (z.1,z.2) ≠ 0 := fun e ↦ z.2.property ((k _).mp e)
  let f : C(I × D,{z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨F (z.1,z.2),ne z⟩,
      (t.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let a : C(D,{z : ℂ // z ≠ 0}) :=
    ⟨fun u ↦ ⟨g u,u.property⟩,(g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have base (u : D) : f (0,u) = (⟨(a u).val^2,pow_ne_zero 2 (a u).property⟩ :
      {z : ℂ // z ≠ 0}) := Subtype.ext (s u)
  let L := cov.liftHomotopy f a base
  let H (z : I × A) := if b : z.2 ∈ D then (L (z.1,⟨z.2,b⟩)).val else 0
  have onD (z : I × A) (b : z.2 ∈ D) : H z = (L (z.1,⟨z.2,b⟩)).val := dite_eq_left b
  have sq (z : I × A) : H z ^ 2 = F z := by
    by_cases b : z.2 ∈ D
    · rw [onD z b]
      exact congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts f a base) (z.1,⟨z.2,b⟩))
    · rw [show H z = 0 from dite_eq_right b,(k z).mpr (not_not.mp b)]
      simp
  have regular : ContinuousOn H B := by
    let w (z : B) : I × D := (z.val.1,⟨z.val.2,z.property⟩)
    have cw : Continuous w :=
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (L.continuous.comp cw)).congr
      (fun z ↦ (onD z.val z.property).symm)
  refine ⟨H,continuous_iff_continuousAt.mpr ?_,sq,?_⟩
  · intro z
    by_cases b : z ∈ B
    · exact regular.continuousAt (op.mem_nhds b)
    have zero : H z = 0 := dite_eq_right b
    have zero' : F z = 0 := by rw [← sq,zero]; simp
    rw [ContinuousAt,zero]
    refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp (t.tendsto z) (ε^2) (sq_pos_of_pos p)] with y hy
    rw [zero',dist_zero_right,← sq,norm_pow] at hy
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 p.le hy
  · intro u
    by_cases b : u ∈ D
    · rw [onD (0,u) b]
      exact congrArg Subtype.val (cov.liftHomotopy_zero f a base ⟨u,b⟩)
    exact (show H (0,u) = 0 from dite_eq_right b).trans (not_not.mp b).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
