module

public import MandelbrotArea.GapVelocityIdentity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the separation of inverse images along a real interval
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace GapVelocity

variable {j n m : ℕ} {z' : ℂ}

@[expose] public def separation (q i n j : ℕ) (t : ℝ) :=
  D q i t^2 * D n j t^2 * (mark q i t - mark n j t)^4

public theorem differential (h : Shadow t q z) (p : Shadow t n z')
    (b : i < q) (d : j < n) :
    HasDerivAt (separation q i n j)
      (-(4 * D q i t^2 * D n j t^2 * (mark q i t - mark n j t)^2) *
          gap q i n j t) t := by
  apply ((((D_slope h b).fun_pow 2).fun_mul ((D_slope p d).fun_pow 2)).fun_mul
    (((velocity h b).fun_sub (velocity p d)).fun_pow 4)).congr_deriv
  simp only [gap,S]
  norm_num
  ring

public theorem compare (h : ∀ x ∈ Icc c a, ∃ z, Shadow x q z)
    (p : ∀ x ∈ Icc c a, ∃ z, Shadow x n z)
    (b : i < q) (d : j < n) (u : ∀ x ∈ Ioo c a, Bound q i x)
    (w : ∀ x ∈ Ioo c a, Bound n j x) :
    AntitoneOn (separation q i n j) (Icc c a) := by
  have e (x) (l : x ∈ Icc c a) :=
    differential (h x l).choose_spec (p x l).choose_spec b d
  refine antitoneOn_of_deriv_nonpos (convex_Icc c a)
    (fun x l ↦ (e x l).continuousAt.continuousWithinAt)
    (fun x l ↦ (e x (interior_subset l)).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro x l
  have y := Ioo_subset_Icc_self l
  rw [(e x y).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    ((u x l).pair (w x l) (h _ y).choose_spec (p _ y).choose_spec b d)

public theorem row_compare (w : Row c q) (b : i < q) (d : j < q)
    (p : ∀ x ∈ Ioo c w.record.root, Bound q (q-1) x) :
    separation q i q j w.record.root ≤ separation q i q j c := by
  have l := w.record.leg.lt.le
  have u (x) (e : x ∈ Icc c w.record.root) := (along w e).exists
  exact compare u u b d (fun x g ↦ (p x g).earlier (by omega))
    (fun x g ↦ (p x g).earlier (by omega)) (left_mem_Icc.mpr l)
    (right_mem_Icc.mpr l) l

end GapVelocity

end
end MandelbrotArea.Rigidity.Segment
