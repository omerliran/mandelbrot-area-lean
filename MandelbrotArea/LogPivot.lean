module

public import MandelbrotArea.LogInterpolation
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
Choose an earlier precritical point at least as close to the
critical value as every other marked point in the critical orbit.
It serves as origin of the logarithmic coordinate.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

public structure Pivot (a : ℂ) (r : ℝ) (n : ℕ) (g Y H : ℂ → ℂ) : Prop extends
    Anchor a r n g where
  early : ∃ j < n, Pull a r j Y
  closest : ∀ i, 0 < i → i ≤ n → ‖a-Y a‖ ≤ ‖a-point g i a‖
  ana : AnalyticOnNhd ℂ H (ball a r)
  zero : H a = 0
  equation : ∀ t ∈ ball a r, exp (H t) = (t-Y t)/(g t-Y t)

public theorem at_pivot (h : Anchor a r n g) (u : j < n) (w : Pull a r j Y)
    (l : ∀ i, 0 < i → i ≤ n → ‖a-Y a‖ ≤ ‖a-point g i a‖) :
    ∃ H, Pivot a r n g Y H := by
  have v (t) (ht : t ∈ ball a r) : g t - Y t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact depth_lt h.free ht u le_rfl (w.ends _ ht) (by rw [← e]; exact h.pull.ends t ht)
  have k : AnalyticOnNhd ℂ (fun t ↦ (t-Y t)/(g t-Y t)) (ball a r) := fun t ht ↦
    (analyticAt_id.sub (w.ana t ht)).div ((h.pull.ana t ht).sub (w.ana t ht)) (v t ht)
  obtain ⟨H,A,b,e⟩ := k.exists_log (fun t ht ↦ div_ne_zero
    (sub_ne_zero.mpr (w.ne h.free u _ ht).symm) (v t ht))
  refine ⟨H,h,⟨j,u,w⟩,l,A,?_,fun t ht ↦ (e _ ht).symm⟩
  rw [b,h.base,div_self (sub_ne_zero.mpr (w.ne h.free u _ (mem_ball_self h.pos)).symm),
    Complex.log_one]

public theorem Anchor.pivot (h : Anchor a r n g) (v : 0 < n) : ∃ Y H, Pivot a r n g Y H := by
  obtain ⟨j,q,u⟩ := Finset.exists_min_image (Finset.Icc 1 n) (fun i ↦ ‖a-point g i a‖)
    ⟨n,Finset.mem_Icc.mpr ⟨v,le_rfl⟩⟩
  rw [Finset.mem_Icc] at q
  exact ⟨_,at_pivot h (show n-j < n by omega) (marks h.pull q.2)
    (fun i hi li ↦ u i (Finset.mem_Icc.mpr ⟨hi,li⟩))⟩

namespace Pivot
variable (p : Pivot a r n g Y H)
include p

public lemma pos_n : 0 < n := by obtain ⟨j,u,_⟩ := p.early; omega

public lemma analytic : AnalyticOnNhd ℂ Y (ball a r) := by
  obtain ⟨_,_,h⟩ := p.early
  exact h.ana

public lemma left (ht : t ∈ ball a r) : g t - Y t ≠ 0 := by
  obtain ⟨_,u,h⟩ := p.early
  apply sub_ne_zero.mpr
  intro v
  exact depth_lt p.free ht u le_rfl (h.ends _ ht) (by rw [← v]; exact p.pull.ends t ht)

public lemma right (ht : t ∈ ball a r) : t - Y t ≠ 0 := by
  obtain ⟨_,u,h⟩ := p.early
  exact sub_ne_zero.mpr (h.ne p.free u t ht).symm

public lemma size (ht : t ∈ ball a r) : ‖Y t‖ ≤ 3 := by
  obtain ⟨_,_,h⟩ := p.early
  exact preimage_bound (p.param ht) (h.ends _ ht)

public lemma dist_base : ‖g a - Y a‖ ≤ 2 := by
  have u := p.closest n p.pos_n le_rfl
  rw [show point g n a = 0 from p.pull.ends _ (mem_ball_self p.pos),sub_zero] at u
  rw [p.base]
  exact u.trans ((Post.of_center p.closed p.first).bounded 0 (Nat.zero_le _))

public lemma dichotomy (v : i ≤ n) :
    EqOn Y (point g i) (ball a r) ∨ ∀ t ∈ ball a r, point g i t - Y t ≠ 0 := by
  obtain ⟨j,u,h⟩ := p.early
  by_cases k : point g i a = Y a
  · have s := mem_ball_self (x := a) p.pos
    have e := (marks p.pull v).ends a s
    rw [k] at e
    have l : j = n-i := (lt_trichotomy j (n-i)).resolve_left
      (fun l ↦ depth_lt p.free s l (Nat.sub_le _ _) (h.ends _ s) e)
      |>.resolve_right (fun l ↦ depth_lt p.free s l u.le e (h.ends _ s))
    subst j
    exact .inl (h.unique (marks p.pull v) p.free u.le s k.symm)
  · exact .inr (fun t ht ↦ sub_ne_zero.mpr ((marks p.pull v).distinct h p.free
      (Nat.sub_le n _) u.le p.pos k t ht))

end Pivot

end
end MandelbrotArea.Rigidity
