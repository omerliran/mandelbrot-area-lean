module

public import MandelbrotArea.BranchCoverage
public import MandelbrotArea.SlopeScore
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
For real parameters on the segment from an exact center,
a moving precritical orbit retains its order relative to zero.
Only continuity and the absence of earlier critical relations are used.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}

lemma positive_interval {f : ℝ → ℝ} (h : ContinuousOn f (Icc c a))
    (e : 0 < f a) (v : ∀ t ∈ Icc c a, f t ≠ 0) (t) (ht : t ∈ Icc c a) :
    0 < f t := by
  by_contra! b
  obtain ⟨x,hx,k⟩ := intermediate_value_Icc ht.2
    (h.mono (Icc_subset_Icc ht.1 le_rfl)) (show (0:ℝ) ∈ Icc (f t) (f a) from ⟨b,e.le⟩)
  exact v x ((Icc_subset_Icc ht.1 le_rfl) hx) k

public lemma signs_on {f : ℝ → ℂ} (h : ContinuousOn f (Icc c a)) (l : c ≤ a)
    (e : (f a).im = 0) (v : ∀ t ∈ Icc c a, f t ≠ 0)
    (s : ∀ t ∈ Icc c a, (f t ^ 2).im = 0) :
    ∀ t ∈ Icc c a, (f t).im = 0 ∧ 0 < (f t).re * (f a).re := by
  have y (t) (ht : t ∈ Icc c a) : (f t).re = 0 ∨ (f t).im = 0 := by
    have p := s t ht
    rw [sq,Complex.mul_im,mul_comm (f t).im,← two_mul] at p
    exact mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left two_ne_zero)
  have nz (t) (ht : t ∈ Icc c a) (u : (f t).im = 0) : (f t).re ≠ 0 :=
    fun m ↦ v _ ht (Complex.ext m u)
  have a0 := nz a (right_mem_Icc.mpr l) e
  have R := Complex.continuous_re.comp_continuousOn h
  have I := Complex.continuous_im.comp_continuousOn h
  have P : ∀ t ∈ Icc c a, 0 < (f t).re^2 - (f t).im^2 := by
    refine positive_interval ((R.pow 2).sub (I.pow 2)) ?_ ?_
    · simpa [e] using sq_pos_of_ne_zero a0
    · intro t ht
      rcases y t ht with p|p
      · have b : (f t).im ≠ 0 := fun m ↦ nz t ht m p
        simp [p,b]
      · simp [p,nz _ ht p]
  have im (t) (ht : t ∈ Icc c a) : (f t).im = 0 := by
    rcases y t ht with p|p
    · have k := P t ht
      rw [p] at k
      nlinarith [sq_nonneg (f t).im]
    · exact p
  exact fun t ht ↦ ⟨im _ ht,positive_interval (R.mul continuousOn_const)
    (mul_self_pos.mpr a0) (fun x hx ↦ mul_ne_zero (nz x hx (im x hx)) a0) _ ht⟩

namespace Anchor
variable (h : Anchor (a:ℂ) r n g) (l : c ≤ a) (b : (c:ℂ) ∈ ball (a:ℂ) r)
include h l b

public lemma backward_signs (u : i ≤ n) : ∀ t ∈ Icc c a,
    (point g i t).im = 0 ∧ (i < n → 0 < (point g i t).re * Q a (i+1)) := by
  have sub (t) (ht : t ∈ Icc c a) : (t:ℂ) ∈ ball (a:ℂ) r := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr l)] at b
    linarith [ht.1]
  induction u using Nat.decreasingInduction with
  | self =>
    intro t ht
    rw [show point g n t = 0 from h.pull.ends _ (sub t ht)]
    simp
  | of_succ i u ih =>
    have p : ContinuousOn (fun t : ℝ ↦ point g i t) (Icc c a) :=
      (marks h.pull (Nat.le_of_succ_le u)).ana.continuousOn.comp
        Complex.continuous_ofReal.continuousOn sub
    have d : point g i a = Q a (i+1) := (meet h.base _).trans (crit_Q _ _)
    have w := signs_on p l (by rw [d,Complex.ofReal_im]) (fun t ht ↦ by
      have k := marks_apart h.free h.pull u le_rfl _ (sub t ht)
      rw [show point g n t = 0 from h.pull.ends _ (sub t ht)] at k
      exact k) (fun t ht ↦ by
        simpa only [point_succ,Complex.add_im,Complex.ofReal_im,add_zero] using (ih t ht).1)
    intro t ht
    have v := w t ht
    rw [d,Complex.ofReal_re] at v
    exact ⟨v.1,fun _ ↦ v.2⟩

end Anchor

end
end MandelbrotArea.Rigidity
