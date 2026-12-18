module

public import MandelbrotArea.OrbitSeparation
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
An unconditional isolation theorem for every precritical branch
crossing the diagonal. The scale is the distance to smaller-period
centers divided by a multiple of the period.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a t b : ℂ} {r : ℝ} {n i m : ℕ} {g : ℂ → ℂ}

public lemma compare (p : 0 < m) (y : 0 < r) {F G : ℂ → ℂ}
    (f : AnalyticOnNhd ℂ F (ball a r)) (u : ∀ z ∈ ball a r, F z ≠ 0)
    (k : ∀ z ∈ ball a r, ‖F z‖ ≤ 6)
    (g : AnalyticOnNhd ℂ G (ball a r)) (v : ∀ z ∈ ball a r, G z ≠ 0)
    (l : ∀ z ∈ ball a r, ‖G z‖ ≤ 6)
    (e : F a = G a) (w : (1/16:ℝ)^m ≤ ‖F a‖)
    (t) (ht : t ∈ ball a (r/(3072*m))) : 2 * ‖F t-G t‖ < ‖G t‖ := by
  have z : 1 ≤ (m:ℝ) := by exact_mod_cast p
  have s := (lt_div_iff₀ (by positivity : 0 < (3072:ℝ)*m)).mp (mem_ball.mp ht)
  have q : t ∈ ball a r := mem_ball.mpr
    (by linarith [mul_le_mul_of_nonneg_right z (dist_nonneg (x := t) (y := a))])
  have h6 : (6:ℝ) ≤ 6^m := le_self_pow₀ (by norm_num) p.ne'
  have d : 32 * m * 6 * 16 * dist t a ≤ r := by linarith
  have A := variation p y (by norm_num : (0:ℝ) < 6) (by norm_num : (0:ℝ) < 16)
    f u (fun x hx ↦ (k x hx).trans h6) w q d
  rw [e] at w A
  have B := variation p y (by norm_num : (0:ℝ) < 6) (by norm_num : (0:ℝ) < 16)
    g v (fun x hx ↦ (l x hx).trans h6) w q d
  have C := norm_sub_le (F t-G a) (G t-G a)
  rw [sub_sub_sub_cancel_right] at C
  have J := norm_sub_norm_le (G a) (G t)
  rw [norm_sub_rev] at J
  linarith [norm_pos_iff.mpr (v a (mem_ball_self y))]

public theorem controlled_path (y : 0 < r) (s : r ≤ 1) (h : clear a r n)
    (p : Pull a r n g) (e : g a = a) (u : 0 < m)
    (k : ∀ i, 0 < i → i ≤ n → (1/16:ℝ)^m ≤ ‖a - critical i a‖) :
    Path a (r/(3072*m)) n g := by
  have w : critical n a = 0 := (meet e n).symm.trans (p.ends a (mem_ball_self y))
  have z : 1 ≤ (m:ℝ) := by exact_mod_cast u
  have l : r/(3072*m) ≤ r := div_le_self y.le (by linarith)
  have q : ball a (r/(3072*m)) ⊆ ball a r := ball_subset_ball l
  refine ⟨by positivity,l.trans s,e,fun t ht ↦ h t (q ht),
    ⟨p.ana.mono q,fun t ht ↦ p.ends t (q ht)⟩,?_⟩
  intro i b v t ht
  have c (x) (hx : x ∈ ball a r) : ‖x‖ ≤ 3 := by
    have o : ‖a‖ ≤ 2 := (Post.of_center w (h _ (mem_ball_self y))).bounded 0 (Nat.zero_le _)
    rw [mem_ball,dist_eq_norm] at hx
    linarith [norm_sub_norm_le x a]
  have T (x) (hx : x ∈ ball a r) := preimage_bound (c _ hx) ((marks p v).ends _ hx)
  rw [← sub_sub_sub_cancel_right t (g t) (point g i t)]
  refine compare u y (analyticOnNhd_id.fun_sub (marks p v).ana)
    (fun x hx ↦ sub_ne_zero.mpr (other h p b v x hx).symm) ?_
    (p.ana.fun_sub (marks p v).ana)
    (fun x hx ↦ sub_ne_zero.mpr (marks_apart h p b v x hx)) ?_
    (by rw [e]) (by rw [meet e]; exact k _ b v) t ht
  · intro x hx
    exact (norm_sub_le _ _).trans (by linarith [c _ hx,T _ hx])
  · intro x hx
    exact (norm_sub_le _ _).trans (by linarith [preimage_bound (c _ hx) (p.ends _ hx),T _ hx])

public theorem isolated_branch (y : 0 < r) (s : r ≤ 1) (h : clear a r n)
    (p : Pull a r n g) (e : g a = a) (hb : b ∈ ball a (r/(3072*(n+1:ℝ))))
    (v : g b = b) : a = b := by
  have w : critical n a = 0 := (meet e n).symm.trans (p.ends a (mem_ball_self y))
  exact (controlled_path y s h p e (Nat.succ_pos n) (fun _ hi li ↦
    gap_at_base w (h _ (mem_ball_self y)) hi li)).unique (by simpa using hb) v

end
end MandelbrotArea.Rigidity
