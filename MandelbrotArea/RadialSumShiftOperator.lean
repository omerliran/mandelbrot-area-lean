module

public import MandelbrotArea.RadialSumExchange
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
# A strict contraction transporting the full parent chart to its satellite disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine.Flow

open scoped Classical

public abbrev State := ↑components × ℕ
public abbrev Space := lp (fun _ : State ↦ ℂ) 2

public lemma norm_energy (x : Space) : HasSum (fun i ↦ ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) x

public lemma mem_space (f : State → ℂ) (h : Summable fun i ↦ ‖f i‖^2) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using h

@[expose] public def gain (w : Turn) (i : ℕ) : ℂ :=
  -w.val^(i+1) / (orderOf w.val:ℂ)^2

public lemma gain_sq (w : Turn) (i : ℕ) : ‖gain w i‖^2 = weight w := by
  rw [gain,norm_div,norm_neg,norm_pow,norm_pow,unit_norm,one_pow,
    Complex.norm_natCast,div_pow,one_pow,← pow_mul,weight]

@[expose] public def child (p : State × Turn) : State := (target (p.1.1,p.2),p.1.2)

public lemma child_injective : Injective child := by
  rintro ⟨⟨U,i⟩,w⟩ ⟨⟨V,j⟩,z⟩ e
  have a : (U,w) = (V,z) := distinct (congrArg Prod.fst e)
  have b : i = j := congrArg Prod.snd e
  cases Prod.mk.inj a with
  | intro u v => subst u v b; rfl

@[expose] public def spread (x : State → ℂ) :=
  Function.extend child (fun p ↦ gain p.2 p.1.2 * x p.1) (fun _ ↦ 0)

public lemma spread_edge (x : State → ℂ) (p : State × Turn) :
    spread x (child p) = gain p.2 p.1.2 * x p.1 :=
  child_injective.extend_apply _ _ _

public lemma spread_zero (x : State → ℂ) (i : State) (h : i ∉ range child) : spread x i = 0 :=
  Function.extend_apply' _ _ _ h

public theorem spread_total (x : Space) :
    HasSum (fun i ↦ ‖spread x i‖^2) (‖x‖^2 * factor) := by
  have a := norm_energy x
  have h := a.mul weights (summable_mul_of_summable_norm a.summable.norm weights.summable.norm)
  refine (child_injective.hasSum_iff (f:=fun i ↦ ‖spread x i‖^2) ?_).mp (h.congr_fun ?_)
  · exact fun i e ↦ by rw [spread_zero _ _ e,norm_zero]; norm_num
  · exact fun p ↦ by rw [comp_apply,spread_edge,norm_mul,mul_pow,gain_sq,mul_comm]

@[expose] public def shift (x : Space) : Space :=
  ⟨spread x,mem_space _ (spread_total x).summable⟩

public theorem shift_norm (x : Space) : ‖shift x‖^2 = ‖x‖^2 * factor :=
  (norm_energy (shift x)).unique (spread_total x)

public lemma shift_sub (x y : Space) : shift (x-y) = shift x - shift y := by
  apply lp.ext
  funext i
  change spread (fun j ↦ x j-y j) i = spread x i - spread y i
  by_cases h : i ∈ range child
  · obtain ⟨p,rfl⟩ := h
    rw [spread_edge,spread_edge,spread_edge,mul_sub]
  rw [spread_zero _ _ h,spread_zero _ _ h,spread_zero _ _ h,sub_zero]

@[expose] public def ratio := √factor

public lemma ratio_nonneg : 0 ≤ ratio := Real.sqrt_nonneg _

public lemma ratio_half : ratio < 1/2 := by
  rw [ratio,Real.sqrt_lt (weights.nonneg weight_nonnegative) (by norm_num)]
  exact factor_quarter.trans_le (by norm_num)

public lemma shift_size (x : Space) : ‖shift x‖ = ratio * ‖x‖ := by
  have s : 0 ≤ factor := weights.nonneg weight_nonnegative
  rw [← Real.sqrt_sq (norm_nonneg _),shift_norm,mul_comm,
    Real.sqrt_mul s,Real.sqrt_sq (norm_nonneg _)]
  rfl

end Affine.Flow

end
end MandelbrotArea.Periods.RadialSum
