module

public import MandelbrotArea.PhaseSpacing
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
Precritical separation persists on a fixed fraction
of a parameter disk free of lower-period centers. Lift the
difference of two marked points to an analytic root.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}

public theorem persistence {f : ℂ → ℂ} (p : 0 < m) (y : 0 < r)
    (h : AnalyticOnNhd ℂ f (ball t (r/2)))
    (s : ∀ x ∈ ball t (r/2), f x ≠ 0)
    (u : ∀ x ∈ ball t (r/2), ‖f x‖ ≤ 6)
    (v : 192 * dist c t ≤ r) (l : (1/4:ℝ)^m ≤ ‖f c‖) :
    (1/8:ℝ)^m ≤ ‖f t‖ := by
  obtain ⟨w,k,_,e⟩ := h.exists_root s p.ne'
  have a := mem_ball_self (x := t) (half_pos y)
  have b : c ∈ ball t (r/2) := mem_ball.mpr (by linarith)
  have g (x) (hx : x ∈ ball t (r/2)) : ‖w x‖ ≤ 6 := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) p.ne',← norm_pow,← e x hx]
    exact (u _ hx).trans (le_self_pow₀ (by norm_num) p.ne')
  have j := Complex.dist_le_div_mul_dist_of_mapsTo_ball k.differentiableOn
    (show MapsTo w (ball t (r/2)) (closedBall (w t) 12) from by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [g _ hz,g _ a])) b
  rw [dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ (half_pos y)] at j
  rw [e c b,norm_pow,pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) p.ne'] at l
  rw [e t a,norm_pow,pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) p.ne']
  have o : ‖w c - w t‖ ≤ 1/8 := by
    apply le_of_mul_le_mul_right _ y
    linarith
  linarith [norm_sub_norm_le (w c) (w t)]

namespace Anchor
variable (h : Anchor a r n g)
include h

public theorem spacing (p : 0 < m) (k : Spacing c n (g c) ((1/4:ℝ)^m))
    (hc : 384*dist c a ≤ r) (ht : 384*dist t a ≤ r) :
    Spacing t n (g t) ((1/8:ℝ)^m) := by
  have y := h.pos
  have l : ball t (r/2) ⊆ ball a r := ball_subset_ball' (by linarith)
  have d : 192 * dist c t ≤ r := by linarith [dist_triangle_right c t a]
  have f : clear t (r/2) n := fun z hz ↦ h.free z (l hz)
  have b : Pull t (r/2) n g :=
    ⟨h.pull.ana.mono l,fun z hz ↦ h.pull.ends z (l hz)⟩
  intro i hi z e nz
  obtain ⟨w,q,j⟩ := moving f hi e (half_pos y)
  have v := q.distinct b f hi le_rfl (half_pos y) (by rwa [j])
  have o : c ∈ ball t (r/2) := mem_ball.mpr (by linarith)
  rw [← j]
  refine persistence (f := fun s ↦ w s - g s) p y (q.ana.fun_sub b.ana) (fun s hs ↦ sub_ne_zero.mpr (v _ hs))
    ?_ d (k i hi _ (q.ends _ o) (v _ o))
  intro s hs
  exact (norm_sub_le _ _).trans (by
    linarith [preimage_bound (h.param (l hs)) (q.ends _ hs),
      preimage_bound (h.param (l hs)) (b.ends _ hs)])

public theorem spaced_stretch (s : Spacing t n (g t) ((1/8:ℝ)^m)) (ht : t ∈ ball a r) :
    ‖stretching g n t‖ ≤ 76032*8^m := by
  cases n with
  | zero =>
    have l : (1:ℝ) ≤ 8^m := one_le_pow₀ (by norm_num)
    simp only [stretching,orbit,norm_one]
    linarith
  | succ n =>
    have v := marks_apart h.free h.pull (Nat.lt_succ_self n) le_rfl t ht
    rw [show point g (n+1) t = 0 from h.pull.ends _ ht] at v
    have u := phase_derivative (h.pull.ends _ ht) v (by positivity) s
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)] at u
    unfold stretching
    linarith [mul_le_mul_of_nonneg_right (h.param ht) (by positivity : (0:ℝ) ≤ 8^m)]

end Anchor

end
end MandelbrotArea.Rigidity
