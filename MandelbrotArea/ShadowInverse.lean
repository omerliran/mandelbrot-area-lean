module

public import MandelbrotArea.CentralInverse
public import MandelbrotArea.RealCenterGap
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
The inverse supplied by the real return intervals and the branch
selected by motion from the canonical center land at exactly the
same preimage of zero.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {x y : ℂ}

namespace Shadow

public lemma unique (h : Shadow c q x) (u : Shadow c q y) : x = y := by
  have l (i) (hi : i ≤ q-1) : (quad (c:ℂ))^[i] x = (quad (c:ℂ))^[i] y := by
    induction hi using Nat.decreasingInduction with
    | self => exact h.ends.trans u.ends.symm
    | of_succ i d e =>
      rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj] at e
      refine (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right ?_
      intro v
      have a := h.signs (i+1) (Nat.succ_pos i) (by omega)
      have b := u.signs (i+1) (Nat.succ_pos i) (by omega)
      rw [realMark,Nat.add_sub_cancel,v,Complex.neg_re,neg_mul] at a
      rw [realMark,Nat.add_sub_cancel] at b
      linarith
  exact l 0 (Nat.zero_le _)

public theorem of_inverse (h : CentralInverse (c:ℂ) (q-1) r g)
    (e : g (Q c q) = c) (u : |Q c q| < r) : Shadow c q (g 0) := by
  let s : ℝ → ℂ := fun t ↦ (t:ℂ) * ↑(Q c q)
  have zero : s 0 = 0 := by simp [s]
  have one : s 1 = Q c q := by simp [s]
  have sub : MapsTo s (Icc 0 1) (ball 0 r) := by
    intro t ht
    rw [mem_ball_zero_iff,show s t = _ from rfl,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt u
  let F (i : ℕ) (t : ℝ) := (quad (c:ℂ))^[i] (g (s t))
  have last (i) : F i 1 = Q c (i+1) := by
    unfold F
    rw [one,e,← critical_eq,crit_Q]
  have l (i) (d : i ≤ q-1) : ∀ t ∈ Icc (0:ℝ) 1,
      (F i t).im = 0 ∧ (i < q-1 → 0 < (F i t).re * Q c (i+1)) := by
    induction d using Nat.decreasingInduction with
    | self =>
      intro t ht
      unfold F
      rw [h.inv _ (sub ht)]
      simp [s]
    | of_succ i b ih =>
      have k : ContinuousOn (F i) (Icc 0 1) :=
        (iterate_entire (c:ℂ) i).continuousOn.comp
          (h.ana.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn sub)
          (fun _ _ ↦ mem_univ _)
      have a := signs_on k zero_le_one (by rw [last,Complex.ofReal_im])
        (fun t ht ↦ h.disjoint (sub ht) b) (fun t ht ↦ by
          simpa only [F,iterate_succ_apply',quad,Complex.add_im,Complex.ofReal_im,add_zero]
            using (ih t ht).1)
      intro t ht
      have f := a t ht
      rw [last,Complex.ofReal_re] at f
      exact ⟨f.1,fun _ ↦ f.2⟩
  refine ⟨h.inv _ (mem_ball_self h.pos),?_,?_⟩
  · intro i b k
    simpa only [F,zero] using (l (i-1) (by omega) 0 (left_mem_Icc.mpr zero_le_one)).1
  · intro i b k
    simpa only [F,zero,Nat.sub_add_cancel b,realMark] using
      (l (i-1) (by omega) 0 (left_mem_Icc.mpr zero_le_one)).2 (by omega)

public theorem spacing (h : Shadow c q x) (w : Row c q) :
    Spacing (c:ℂ) (q-1) x (|Q c q|^2/64) := by
  obtain ⟨g,k,f⟩ := w.inverse_uniform
  have a := abs_pos.mpr w.track.nonzero
  have u : CentralInverse (c:ℂ) (q-1) (23/20*|Q c q|) g :=
    ⟨by positivity,fun _ hz ↦ (f _ hz).2,fun _ hz ↦ (f _ hz).1⟩
  have e := h.unique (of_inverse u k (by linarith))
  rw [e]
  apply u.spacing
  rw [← e]
  change 4 * _ * realWeight c x q ≤ _
  linarith [mul_le_mul_of_nonneg_right (h.scale w) a.le]

end Shadow

end
end MandelbrotArea.Rigidity
