module

public import MandelbrotArea.RadialSumAngles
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
# An exact sum for the first-order parts of every main satellite
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

public lemma exists_first : ∃ U : ↑components, period U = 1 := by
  have e : (Collar.block 1).Nonempty := by
    by_contra t
    have d := Collar.area_block 1
    rw [Finset.not_nonempty_iff_eq_empty.mp t,Finset.sum_empty,area,layer_one,
      Interior.cardioid_area] at d
    linarith [Real.pi_pos]
  exact e.imp fun _ v ↦ Collar.mem_block.mp v

@[expose] public def first := exists_first.choose

public lemma first_period : period first = 1 := exists_first.choose_spec

public lemma only_first : period U = 1 ↔ U = first := by
  refine ⟨fun t ↦ ?_,fun e ↦ e ▸ first_period⟩
  have y : (Spectrum.families 1).card ≤ 1 := by simpa using Spectrum.families_bound one_pos
  apply Finset.card_le_one.mp y
  · rw [Spectrum.families_iff one_pos,t]
  · rw [Spectrum.families_iff one_pos,first_period]

public lemma first_area : volume.real first.val = 3*π/8 := by
  classical
  have s : Collar.block 1 = {first} := by
    ext U
    rw [Finset.mem_singleton,Collar.mem_block,only_first]
  rw [← Interior.cardioid_area,← layer_one,← area,Collar.area_block,s,Finset.sum_singleton]

public abbrev Edge := ↑components × Turn

@[expose] public def target (e : Edge) : ↑components := satellite e.1 e.2.val

public lemma contact (U : ↑components) (w : Turn) :
    ∃ R, Contact U (target (U,w)) w.val (orderOf w.val) R :=
  (attaches U w.property).contact

public theorem distinct : Injective target := by
  rintro ⟨U,w⟩ ⟨V,z⟩ h
  obtain ⟨_,a⟩ := contact U w
  obtain ⟨_,b⟩ := contact V z
  rw [h] at a
  obtain ⟨t,v⟩ := parent_unique a b
  exact Prod.ext t (Subtype.ext v)

public theorem in_range : U ∈ range target ↔ deriv (extended U) 1 ≠ 0 := by
  constructor
  · rintro ⟨⟨V,w⟩,rfl⟩
    obtain ⟨_,b⟩ := contact V w
    exact b.nonzero
  intro e
  obtain ⟨V,w,q,R,a⟩ := incoming U e
  have u : 1 < orderOf w := (IsPrimitiveRoot.iff_orderOf.mp a.primitive).symm ▸ a.many
  obtain ⟨_,b⟩ := contact V ⟨w,u⟩
  exact ⟨_,child_unique b a⟩

public lemma first_not_target : first ∉ range target := by
  rintro ⟨⟨V,w⟩,e⟩
  obtain ⟨_,a⟩ := contact V w
  have l : period V < period (target (V,w)) := by
    rw [a.periods]
    exact lt_mul_of_one_lt_right (period_pos V) w.property
  rw [e,first_period] at l
  exact (show 1 ≤ period V from period_pos V).not_gt l

/-- Area of the affine approximation at a specified multiplier. -/
@[expose] public def linearArea (U : ↑components) (w : ℂ) :=
  π * ‖deriv (extended U) w‖^2

public theorem transport (U : ↑components) (w : Turn) :
    linearArea (target (U,w)) 1 = weight w * linearArea U w.val := by
  obtain ⟨_,a⟩ := contact U w
  have h : 0 < (orderOf w.val:ℝ) := by exact_mod_cast zero_lt_one.trans w.property
  rw [linearArea,linearArea,← a.speed,weight]
  field_simp

public theorem first_linear (w : Turn) : linearArea first w.val = π * slope w.val := by
  have h : ‖w.val‖ = 1 := (IsPrimitiveRoot.orderOf _).norm'_eq_one
    (zero_lt_one.trans w.property).ne'
  have d : HasDerivAt Interior.parameter ((1-w.val)/2) w.val := by
    refine (((hasDerivAt_id' w.val).div_const 2).fun_sub
      ((hasDerivAt_pow 2 w.val).div_const 4)).congr_deriv ?_
    push_cast
    ring
  rw [linearArea,(cardioid first_period h).deriv_eq,d.deriv,slope,norm_div]
  norm_num
  ring

public theorem first_children :
    HasSum (fun w : Turn ↦ linearArea (target (first,w)) 1) (π*base) := by
  refine (slopes.mul_left π).congr_fun ?_
  intro w
  rw [transport,first_linear,mul_left_comm]

end Affine

end
end MandelbrotArea.Periods.RadialSum
