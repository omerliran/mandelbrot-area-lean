module

public import MandelbrotArea.BranchIsolation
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
Transport the center Jacobian to a nearby parameter.
The dynamical derivative is taken on the moving precritical orbit,
so it has no zeros on a disk free of earlier centers.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c : ℂ} {r : ℝ} {n i : ℕ} {g : ℂ → ℂ}

public structure Anchor (a : ℂ) (r : ℝ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  free : clear a r n
  pull : Pull a r n g
  base : g a = a

@[expose] public def stretching (g : ℂ → ℂ) (i : ℕ) (t : ℂ) := (orbit t (g t) i).2

@[expose] public def transport (a : ℂ) (r : ℝ) (n : ℕ) (g : ℂ → ℂ) (t : ℂ) : ℂ :=
  r * stretching g n t ^ 2 * dslope (fun x ↦ x - g x) a t

public lemma stretch_step (g : ℂ → ℂ) (i : ℕ) (t : ℂ) :
    stretching g (i+1) t = 2 * point g i t * stretching g i t := by
  simp only [stretching,orbit,(state _ _ i).1,point]

namespace Anchor
variable (h : Anchor a r n g)
include h

public lemma closed : critical n a = 0 :=
  (meet h.base n).symm.trans (h.pull.ends a (mem_ball_self h.pos))

public lemma first : ∀ i < n, critical i a ≠ 0 := h.free _ (mem_ball_self h.pos)

public lemma param {t : ℂ} (ht : t ∈ ball a r) : ‖t‖ ≤ 3 := by
  have v : ‖a‖ ≤ 2 := (Post.of_center h.closed h.first).bounded 0 (Nat.zero_le _)
  rw [mem_ball,dist_eq_norm] at ht
  linarith [norm_sub_norm_le t a,h.small]

public lemma control (u : i ≤ n) {t : ℂ} (ht : t ∈ ball a r) :
    ‖point g i t‖ ≤ 3 := preimage_bound (h.param ht) ((marks h.pull u).ends _ ht)

public lemma regular (u : i ≤ n) :
    AnalyticOnNhd ℂ (stretching g i) (ball a r) ∧
    (∀ t ∈ ball a r, stretching g i t ≠ 0) ∧
    (∀ t ∈ ball a r, ‖stretching g i t‖ ≤ 6^i) := by
  induction i with
  | zero =>
    simp only [stretching,orbit]
    exact ⟨analyticOnNhd_const,fun _ _ ↦ one_ne_zero,by simp⟩
  | succ i ih =>
    obtain ⟨b,k,q⟩ := ih (Nat.le_of_succ_le u)
    refine ⟨fun t ht ↦ ?_,fun t ht ↦ ?_,fun t ht ↦ ?_⟩
    · exact ((analyticAt_const.mul ((marks h.pull (Nat.le_of_succ_le u)).ana _ ht)).mul
        (b _ ht)).congr (Eventually.of_forall fun x ↦ (stretch_step g i x).symm)
    · rw [stretch_step]
      have v := marks_apart h.free h.pull u le_rfl t ht
      rw [show point g n t = 0 from h.pull.ends _ ht] at v
      exact mul_ne_zero (mul_ne_zero two_ne_zero v) (k _ ht)
    · rw [stretch_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp,pow_succ,mul_comm (6^i)]
      exact mul_le_mul (by linarith [h.control (Nat.le_of_succ_le u) ht]) (q t ht)
        (norm_nonneg _) (by norm_num)

public lemma at_base : transport a r n g a = r * centerDerivative a n / 2 := by
  have m := h.pull.crossing (k := 0) h.pos h.base (by simpa using h.free)
  simp only [Nat.zero_add,critical,deriv_id] at m
  rw [show dyn a 0 = 1 by rfl,one_mul] at m
  rw [transport,dslope_same,
    ((hasDerivAt_id' a).fun_sub (h.pull.ana a (mem_ball_self h.pos)).differentiableAt.hasDerivAt).deriv,
    stretching,h.base,centerDerivative,m]
  unfold dyn
  ring

public lemma at_other (c : ℂ) : (c-a)*transport a r n g c =
    r * stretching g n c ^ 2 * (c-g c) := by
  unfold transport
  have q := sub_smul_dslope (fun t ↦ t-g t) a c
  rw [smul_eq_mul,h.base,sub_self,sub_zero] at q
  rw [mul_left_comm,q]

end Anchor

end
end MandelbrotArea.Rigidity
