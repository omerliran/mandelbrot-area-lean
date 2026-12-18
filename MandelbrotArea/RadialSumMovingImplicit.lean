module

public import MandelbrotArea.RadialSumMovingSeparate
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
# Two independent partial derivatives recover both factors of the boundary form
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
open Split (Pair flip)
open Polynomial

variable {ι : Type*} [Fintype ι] {F : ℂ → ι → ℂ}

public lemma reduced_ne (h : Injective (F z)) (u : ι) :
    (other (F z) u).eval (F z u) ≠ 0 := by
  rw [other,Lagrange.eval_nodal]
  exact Finset.prod_ne_zero_iff.mpr fun t e ↦ sub_ne_zero.mpr fun q ↦
    (Finset.mem_erase.mp e).1 (h q.symm)

public lemma simple (h : Injective (F z)) (u : ι) :
    (derivative (monicPart (F z))).eval (F z u) ≠ 0 := by
  rw [decompose _ u,derivative_mul,derivative_sub,derivative_X,derivative_C,
    sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
  exact reduced_ne h u

public lemma implicit {P : ℂ → ℂ[X]} (v : ∀ᶠ x in 𝓝 z, P x = monicPart (F x))
    (h : Injective (F z)) (d : ∀ u, DifferentiableAt ℂ (fun x ↦ F x u) z)
    (u : ι) (e : HasDerivAt (fun x ↦ F x u) a z) :
    -deriv (fun x ↦ (P x).eval (F z u)) z / (derivative (P z)).eval (F z u) = a := by
  let G := fun x ↦ (other (F x) u).eval (F z u)
  have g : DifferentiableAt ℂ G z := by
    simp only [G,other,Lagrange.eval_nodal]
    exact DifferentiableAt.fun_finsetProd fun i _ ↦ (d i).const_sub _
  have b : (fun x ↦ (P x).eval (F z u)) =ᶠ[𝓝 z] (fun x ↦ (F z u - F x u) * G x) := by
    filter_upwards [v] with x l
    rw [l,decompose _ u,eval_mul,eval_sub,eval_X,eval_C]
  rw [b.deriv_eq,((e.const_sub (F z u)).fun_mul g.hasDerivAt).deriv,sub_self,zero_mul,add_zero,
    v.self_of_nhds,decompose _ u,derivative_mul,derivative_sub,derivative_X,derivative_C,
    sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    div_eq_iff (reduced_ne h u)]
  simp [G]

@[expose] public def markDeriv (p : ℕ) (w x : ℂ) :=
  -deriv (fun ξ ↦ (eliminant p ξ w (conj w)).eval x) Split.weight /
    (derivative (eliminant p Split.weight w (conj w))).eval x

@[expose] public def firstDeriv (p : ℕ) (w x : ℂ) :=
  -deriv (fun z ↦ (eliminant p Split.weight z (conj w)).eval x) w /
    (derivative (eliminant p Split.weight w (conj w))).eval x

public theorem mark_deriv (t : 0 < p) (l : ‖w‖ ≤ 1) (h : regular p w) (u : Pair p) :
    markDeriv p w (mark Split.weight w (conj w) u) =
      extended u.1.val w - extended u.2.val (conj w) := by
  have b : ‖conj w‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have d (u : Pair p) : HasDerivAt (fun ξ ↦ mark ξ w (conj w) u)
      (extended u.1.val w - extended u.2.val (conj w)) Split.weight := by
    simpa only [mark,one_mul,neg_mul,sub_eq_add_neg] using
      ((hasDerivAt_id' Split.weight).mul_const (extended u.1.val w)).fun_add
        (((hasDerivAt_id' Split.weight).const_sub 1).mul_const (extended u.2.val (conj w)))
  exact implicit (P:=fun ξ ↦ eliminant p ξ w (conj w)) (F:=fun ξ ↦ mark ξ w (conj w))
    (Eventually.of_forall (eliminant_eq t l b)) h (fun v ↦ (d v).differentiableAt) u (d u)

public theorem first_deriv (t : 0 < p) (l : ‖w‖ ≤ 1) (h : regular p w) (u : Pair p) :
    firstDeriv p w (mark Split.weight w (conj w) u) =
      Split.weight * deriv (extended u.1.val) w := by
  have b : ‖conj w‖ ≤ 1 := by rwa [RCLike.norm_conj]
  have d (u : Pair p) : HasDerivAt (fun z ↦ mark Split.weight z (conj w) u)
      (Split.weight * deriv (extended u.1.val) w) w :=
    ((at_circle u.1.val l).differentiableAt.hasDerivAt.const_mul Split.weight).add_const _
  exact implicit (P:=fun z ↦ eliminant p Split.weight z (conj w))
    (F:=fun z ↦ mark Split.weight z (conj w))
    ((eliminant_near t l b).mono fun _ e ↦ e _) h (fun v ↦ (d v).differentiableAt) u (d u)

/-- Green integrand computed directly from the finite eliminant. -/
@[expose] public def form (p : ℕ) (w x : ℂ) :=
  (π:ℂ)*w*(firstDeriv p w x/Split.weight) * (x-Split.weight * markDeriv p w x)

@[expose] public def value (p : ℕ) (w : ℂ) :=
  ∑ x ∈ select p w, form p w x

public theorem form_eq (t : 0 < p) (l : ‖w‖ ≤ 1) (h : regular p w) (u : Node p) :
    form p w (point w u) = flux (extended u.val) w := by
  rw [form,point_eq l h,first_deriv t l h,mark_deriv t l h,flux,mark,flip_chart u l,
    mul_div_cancel_left₀ _ Split.nonzero.1]
  ring

public theorem value_eq (t : 0 < p) (l : ‖w‖ ≤ 1) (h : regular p w) :
    value p w = ∑ u : Node p, flux (extended u.val) w := by
  rw [value,select_eq t l h,Finset.sum_image (point_inj l h).injOn]
  exact Finset.sum_congr rfl fun u _ ↦ form_eq t l h u

end TracePair.Moving

end
end MandelbrotArea.Periods.RadialSum
