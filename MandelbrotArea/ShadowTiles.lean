module

public import MandelbrotArea.SecantCoverage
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

/-!
The real precritical orbit is uniquely determined at every level.
Its visits belong to the real return intervals, even if no continuation
to the parameter of the center has been established.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

public theorem distinguished (w : Row c q) : ∃! z, Shadow c q z := by
  obtain ⟨g,k,f⟩ := w.inverse_uniform
  have a := abs_pos.mpr w.track.nonzero
  have u : CentralInverse (c:ℂ) (q-1) (23/20*|Q c q|) g :=
    ⟨by positivity,fun _ hz ↦ (f _ hz).2,fun _ hz ↦ (f _ hz).1⟩
  have h := Shadow.of_inverse u k (by linarith)
  exact ⟨_,h,fun _ p ↦ p.unique h⟩

namespace Shadow
variable (h : Shadow c q z) (w : Row c q)
include h w

public theorem inside (b : 0 < i) (v : i ≤ q) : realMark c z i ∈ tile c q i := by
  induction v using Nat.decreasingInduction with
  | self =>
    rw [realMark,h.ends,Complex.zero_re]
    exact w.crosses
  | of_succ i l ih =>
    have t := ih (by omega)
    rw [h.next b l,image_ends] at t
    obtain ⟨y,e,j⟩ := intermediate_value_uIcc
      (show Continuous (realMap c) from (continuous_id.pow 2).add continuous_const).continuousOn t
    rw [uIcc_of_le (ordered c q i)] at e
    rw [realMap,realMap,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at j
    have k : 0 < y*Q c i := by
      have a := in_first c q i
      rcases w.track.side b l with p|p
      · exact mul_pos (p.trans_le e.1) (p.trans_le a.1)
      · exact mul_pos_of_neg_of_neg (e.2.trans_lt p) (a.2.trans_lt p)
    rcases j with j|j
    · rwa [← j]
    · rw [j,neg_mul] at k
      linarith [h.signs i b l]

public lemma value_real : (z.re:ℂ) = z := h.coe one_pos w.pos

public theorem right : c < z.re := by
  have k : c ≤ z.re := by
    have v := (h.inside w one_pos w.pos).1
    rw [start_lo] at v
    exact v
  refine lt_of_le_of_ne k (fun e ↦ ?_)
  have d : (c:ℂ) = z := (congrArg Complex.ofReal e).trans (h.value_real w)
  have l := w.value
  rw [critical_eq,congrArg ((quad (c:ℂ))^[q-1]) d,h.ends] at l
  exact w.track.nonzero (Complex.ofReal_eq_zero.mp l.symm)

public lemma matching (b : 0 < i) (v : i < q) :
    0 < realMark c z i * Q w.record.root i :=
  RealBounds.pos_trans (h.signs _ b v) (w.record.same b v)

omit w in
public lemma nonzero (b : i < q-1) : stateAt c z i ≠ 0 := by
  intro t
  have k := h.signs (i+1) (Nat.succ_pos _) (by omega)
  rw [realMark,Nat.add_sub_cancel,← stateAt,t,Complex.zero_re,zero_mul] at k
  exact lt_irrefl _ k

end Shadow

end
end MandelbrotArea.Rigidity
