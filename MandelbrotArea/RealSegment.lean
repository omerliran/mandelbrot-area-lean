module

public import MandelbrotArea.ThetaCoverage
public import MandelbrotArea.EndpointCoverage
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
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The distinguished preimage on the full real segment

Number the marks in reverse order, starting with zero. The same
signed square-root formula works at every parameter between a real
renormalization level and its first center, including both endpoints.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Segment

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

variable {t : ℝ}

public lemma at_center (h : Hit a q) : Shadow a q a := by
  refine ⟨?_,?_,?_⟩
  · rw [← critical_eq]
    exact h.complex.1
  · intro i p _
    rw [← critical_eq,crit_Q,Nat.sub_add_cancel p,Complex.ofReal_im]
  · intro i p b
    rw [realMark,← critical_eq,crit_Q,Nat.sub_add_cancel p,Complex.ofReal_re,← sq]
    exact sq_pos_of_ne_zero (h.first i p b)

public lemma along (w : Row c q) (b : t ∈ Icc c w.record.root) :
    ∃! z, Shadow t q z := by
  suffices ∃ z, Shadow t q z by
    obtain ⟨x,h⟩ := this
    exact ⟨x,h,fun _ a ↦ a.unique h⟩
  rcases b.2.eq_or_lt with e|e
  · subst t
    exact ⟨_,at_center w.record.hit⟩
  have h := w.along ⟨b.1,e⟩
  obtain ⟨k,p,u⟩ := h.margin
  obtain ⟨g,y,f⟩ := h.inverse p u
  have l := abs_pos.mpr h.nonzero
  have v := lt_mul_of_one_lt_left l p
  exact ⟨_,Shadow.of_inverse
    (r:=k*|Q t q|) ⟨l.trans v,fun _ r ↦ (f _ r).2,fun _ r ↦ (f _ r).1⟩ y v⟩

/-- Read a precritical chain backwards, using the signs of the forward orbit. -/
@[expose] public def mark (q : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | i+1 => fun t ↦ if 0 < Q t (q-(i+1)) then √(mark q i t-t) else -√(mark q i t-t)

public lemma identify (h : Shadow t q z) (u : i < q) :
    mark q i t = realMark t z (q-i) := by
  induction i with
  | zero => simp [mark,realMark,h.ends]
  | succ i ih =>
    have p : 0 < q-(i+1) := by omega
    have b : q-(i+1)<q := by omega
    have l := h.signs _ p b
    simp only [mark]
    rw [ih (by omega),show q-i=q-(i+1)+1 by omega,h.next p b,realMap,
      add_sub_cancel_right,Real.sqrt_sq_eq_abs]
    rcases mul_pos_iff.mp l with a|a
    · simp [a.2,abs_of_pos a.1]
    · simp [not_lt.mpr a.2.le,abs_of_neg a.1]

public lemma start (h : Shadow t q z) (p : 0 < q) : mark q (q-1) t = z.re := by
  rw [identify h (by omega),show q-(q-1)=1 by omega]
  rfl

public lemma mark_ne (h : Shadow t q z) (u : i < q-1) :
    mark q (i+1) t ≠ 0 := by
  rw [identify h (by omega)]
  exact left_ne_zero_of_mul (h.signs _ (by omega) (by omega)).ne'

public lemma mark_step (h : Shadow t q z) (u : i < q-1) :
    mark q i t = mark q (i+1) t^2 + t := by
  rw [identify h (by omega),identify h (by omega),show q-i=q-(i+1)+1 by omega,
    h.next (by omega) (by omega)]
  rfl

private lemma analytic_root {f : ℝ → ℝ} (h : AnalyticAt ℝ f t) (p : 0 < f t) :
    AnalyticAt ℝ (fun x ↦ √(f x)) t := by
  refine ((h.log p).mul (analyticAt_const (v := (1/2:ℝ)))).rexp.congr ?_
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds p)] with x hx
  exact (Real.sqrt_eq_rpow (f x) |>.trans (Real.rpow_def_of_pos hx _)).symm

public lemma analytic_mark (h : Shadow t q z) (u : i < q) : AnalyticAt ℝ (mark q i) t := by
  induction i with
  | zero => rw [mark]; exact analyticAt_const
  | succ i ih =>
    have p : i < q-1 := by omega
    have l : 0 < mark q i t - t := by
      rw [mark_step h p,add_sub_cancel_right]
      exact sq_pos_of_ne_zero (mark_ne h p)
    have a := analytic_root ((ih (by omega)).sub analyticAt_id) l
    have b := (analytic_Q (q-(i+1)) t).continuousAt
    have v := right_ne_zero_of_mul (h.signs (q-(i+1)) (by omega) (by omega)).ne'
    rcases v.lt_or_gt with k|k
    · refine a.neg.congr ?_
      filter_upwards [b.eventually (gt_mem_nhds k)] with x hx
      simp [mark,not_lt.mpr hx.le]
    · refine a.congr ?_
      filter_upwards [b.eventually (lt_mem_nhds k)] with x hx
      simp [mark,hx]

public lemma near_step (h : Shadow t q z) (u : i < q-1) :
    mark q i =ᶠ[𝓝 t] fun x ↦ mark q (i+1) x^2+x := by
  have p : 0 < mark q i t - t := by
    rw [mark_step h u,add_sub_cancel_right]
    exact sq_pos_of_ne_zero (mark_ne h u)
  have a := ((analytic_mark h (i := i) (by omega)).sub analyticAt_id).continuousAt
  filter_upwards [a.eventually (lt_mem_nhds p)] with x hx
  have b : 0 < mark q i x-x := hx
  simp only [mark]
  split <;> simp [Real.sq_sqrt b.le]

end Segment

end
end MandelbrotArea.Rigidity
