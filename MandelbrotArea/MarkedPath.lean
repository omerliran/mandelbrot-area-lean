module

public import MandelbrotArea.CenterRigidity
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
Move the critical value to a chosen preimage. The
straight segment is safe when the displacement is small compared
to the other marked points.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a z : ℂ} {r : ℝ} {n i j : ℕ} {g : ℂ → ℂ}

@[expose] public def point (g : ℂ → ℂ) (i : ℕ) (t : ℂ) := (quad t)^[i] (g t)

public lemma point_succ (g : ℂ → ℂ) (i : ℕ) (t : ℂ) :
    point g (i+1) t = point g i t ^ 2 + t := by
  rw [point,iterate_succ_apply',quad,point]

public lemma meet {t : ℂ} (b : g t = t) (i : ℕ) : point g i t = critical i t := by
  rw [point,b,critical_eq]

public lemma marks (p : Pull a r n g) (u : i ≤ n) : Pull a r (n-i) (point g i) := by
  constructor
  · induction i with
    | zero => exact p.ana
    | succ i ih =>
      exact fun t ht ↦ ((ih (Nat.le_of_succ_le u) t ht).pow 2 |>.add analyticAt_id).congr
        (Eventually.of_forall fun z ↦ (point_succ _ _ _).symm)
  · intro t ht
    rw [point,← iterate_add_apply,Nat.sub_add_cancel u]
    exact p.ends _ ht

public lemma preimage_bound {x c : ℂ} (v : ‖c‖ ≤ 3) (p : (quad c)^[n] x = 0) :
    ‖x‖ ≤ 3 := by
  induction n generalizing x with
  | zero => change x = 0 at p; simp [p]
  | succ n ih =>
    have e := ih (x := quad c x) p
    have u : ‖x‖^2 ≤ 3+3 := by
      rw [← norm_pow]
      have q := (norm_sub_le (quad c x) c).trans (add_le_add e v)
      rwa [quad,add_sub_cancel_right] at q
    nlinarith

public lemma marks_apart (h : clear a r n) (p : Pull a r n g) (u : i < j) (v : j ≤ n)
    (t) (ht : t ∈ ball a r) : point g i t ≠ point g j t := by
  intro e
  apply depth_lt h ht (show n-j < n-i by omega) (Nat.sub_le n i)
    ((marks p v).ends _ ht)
  rw [← e]
  exact (marks p (u.le.trans v)).ends _ ht

public lemma other (h : clear a r n) (p : Pull a r n g) (u : 0 < i) (v : i ≤ n)
    (t) (ht : t ∈ ball a r) : point g i t ≠ t :=
  (marks p v).ne h (by omega) _ ht

public structure Path (a : ℂ) (r : ℝ) (n : ℕ) (g : ℂ → ℂ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  base : g a = a
  free : clear a r n
  pull : Pull a r n g
  near : ∀ i, 0 < i → i ≤ n → ∀ t ∈ ball a r, 2 * ‖t - g t‖ < ‖g t - point g i t‖

namespace Path
variable (h : Path a r n g)
include h

public lemma closed : critical n a = 0 := by
  rw [critical_eq]
  exact (congrArg ((quad a)^[n]) h.base.symm).trans (h.pull.ends a (mem_ball_self h.pos))

public lemma small_base : ‖a‖ ≤ 2 := (Post.of_center h.closed
    (h.free a (mem_ball_self h.pos))).bounded 0 (Nat.zero_le _)

public lemma parameter {t : ℂ} (ht : t ∈ ball a r) : ‖t‖ ≤ 3 := by
  rw [mem_ball,dist_eq_norm] at ht
  linarith [norm_sub_norm_le t a,h.small_base,h.small]

public lemma control (u : i ≤ n) {t : ℂ} (ht : t ∈ ball a r) :
    ‖point g i t‖ ≤ 3 := preimage_bound (h.parameter ht) ((marks h.pull u).ends _ ht)

end Path

end
end MandelbrotArea.Rigidity
