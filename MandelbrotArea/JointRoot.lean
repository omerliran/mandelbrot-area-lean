module

public import MandelbrotArea.LiftConvergence
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Contractible

/-!
On a convex open set of parameters, all square roots
required for lifting can be chosen holomorphically with prescribed
value at one point. This includes disks times disks.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f g : E → ℂ} {a : E} {p : ℂ}

lemma local_log (h : AnalyticAt ℂ f a) (y : ContinuousAt g a) (v : f a ≠ 0)
    (e : ∀ᶠ z in 𝓝 a, exp (g z) = f z) : AnalyticAt ℂ g a := by
  let H := fun z ↦ log (f z / f a) + g a
  have b : AnalyticAt ℂ H a :=
    ((h.div_const.clog (by simp [v])).add analyticAt_const)
  have k : H a = g a := by simp [H,v]
  apply b.congr
  have l : ‖H a - g a‖ < π := by rw [k,sub_self,norm_zero]; positivity
  filter_upwards [e,h.continuousAt.eventually_ne v,
    (b.continuousAt.sub y).norm.eventually_lt continuousAt_const l] with z ez nz sz
  have q : |(H z - g z).im| < π := (abs_im_le_norm _).trans_lt sz
  apply sub_eq_zero.mp
  rw [← log_exp (abs_lt.mp q).1 (abs_lt.mp q).2.le,exp_sub]
  unfold H
  rw [exp_add,exp_log (div_ne_zero nz v),e.self_of_nhds,ez,div_mul_cancel₀ _ v,
    div_self nz,log_one]

public theorem joint_root (o : IsOpen U) (u : Convex ℝ U) (x : a ∈ U)
    (h : AnalyticOnNhd ℂ f U) (v : ∀ z ∈ U, f z ≠ 0) (e : p^2 = f a) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ g a = p ∧ ∀ z ∈ U, g z ^ 2 = f z := by
  have : ContractibleSpace U := u.contractibleSpace ⟨a,x⟩
  have s : IsSimplyConnected U := by unfold IsSimplyConnected; infer_instance
  obtain ⟨L,d,b⟩ := Complex.exists_continuousOn_eqOn_exp_comp s o h.continuousOn
    (by rintro ⟨z,hz,e⟩; exact v _ hz e)
  have l : AnalyticOnNhd ℂ L U := by
    intro t ht
    exact local_log (h t ht) (d.continuousAt (o.mem_nhds ht)) (v t ht)
      (by filter_upwards [o.mem_nhds ht] with z hz using b hz)
  let g := fun z ↦ exp (L z / 2)
  have k : AnalyticOnNhd ℂ g U := fun z hz ↦ (l z hz).div_const.cexp'
  have w (z) (hz : z ∈ U) : g z ^ 2 = f z := by
    unfold g
    rw [← exp_nat_mul, Nat.cast_ofNat,mul_div_cancel₀ _ two_ne_zero]
    exact b hz
  rcases eq_or_eq_neg_of_sq_eq_sq p (g a) (e.trans (w a x).symm) with t|t
  · exact ⟨g,k,t.symm,w⟩
  · exact ⟨-g,k.neg,t.symm,fun z hz ↦ by rw [Pi.neg_apply,neg_sq,w z hz]⟩

public lemma root_unique (o : IsOpen U) (u : IsPreconnected U) (x : a ∈ U)
    (h : AnalyticOnNhd ℂ f U) (k : AnalyticOnNhd ℂ g U) (v : f a ≠ 0) (e : f a = g a)
    (w : ∀ z ∈ U, f z ^ 2 = g z ^ 2) : EqOn f g U := by
  apply h.eqOn_of_preconnected_of_eventuallyEq k u x
  have y : f a + g a ≠ 0 := by rw [← e,← two_mul]; exact mul_ne_zero two_ne_zero v
  filter_upwards [o.mem_nhds x, ((h a x).continuousAt.add (k a x).continuousAt).eventually_ne y]
    with z hz l
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (w z hz)).resolve_right
    (fun j ↦ l (show f z + g z = 0 by rw [j,neg_add_cancel]))

end
end MandelbrotArea.Rigidity
