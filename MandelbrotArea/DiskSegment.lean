module

public import MandelbrotArea.DiskAttraction
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing dynamical derivatives at two visits

The adjustable disk radius keeps the loss close to one when the
endpoints are close compared with the distance to the earlier orbit.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

@[expose] public def NoShort (c : ℂ) (n : ℕ) : Prop :=
  ∀ q ≤ n, c ∉ test q

public lemma no_short (h : InfiniteReturns c) (n : ℕ) : NoShort c n :=
  fun _ _ t ↦ h.exceptional_mem.2 (mem_iUnion.mpr ⟨_,t⟩)

public lemma NoShort.weaken (s : NoShort c n) (l : i ≤ n) : NoShort c i :=
  fun q h ↦ s q (h.trans l)

public lemma chain_rule (l : i ≤ n) :
    dyn c n = mulAt c (critical i c) (n-i) * dyn c i := by
  rw [critical_eq]
  have j := NeutralCycle.weight_add c c (n-i) i
  rw [Nat.sub_add_cancel l] at j
  exact j

public lemma equal_segment (s : NoShort c n) (l : i < n)
    (e : critical i c = critical n c) : ‖dyn c i‖ ≤ ‖dyn c n‖ := by
  rw [chain_rule l.le,norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  by_contra! t
  have h : (quad c)^[n-i] (critical i c) = critical i c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq,← critical_eq]
    exact e.symm
  exact s _ (Nat.sub_le _ _) ⟨_,(state _ _ _).1.trans h,t⟩

public lemma radius_le (d : c ∉ test q) (h : Pullback c z q R g)
    {b : ℝ} (p : 0 < b) (l : b ≤ 1) :
    b * ‖deriv g 0‖ ≤ (1+b)^2 * (dist (g 0) z + b*R) := by
  rcases l.eq_or_lt with rfl|r
  · have b : ‖deriv g 0‖ ≤ 4*(dist (g 0) z + R) := by
      by_contra! t
      have u := h.pos
      obtain ⟨A,i,j⟩ := exists_between
        (show R < ‖deriv g 0‖/4 - dist (g 0) z by linarith)
      apply d (disk_attracts (z:=z) u i ?_)
      intro w v
      have y : w ∈ ball (g 0) (‖deriv g 0‖/4) := mem_ball.mpr (by
        linarith only [mem_ball.mp v,j,dist_triangle_right w (g 0) z])
      obtain ⟨x,m,rfl⟩ := koebe_quarter h.ana h.inj y
      rw [h.solves _ m,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_of_nonneg u.le]
      exact (mul_lt_of_lt_one_right u (mem_ball_zero_iff.mp m)).le
    linarith
  exact radius_bound d h p r

public lemma segment_bound (s : NoShort c n) (l : i < n)
    (p : 0 < R) (v : ∀ k < n-i, R ≤ dist (critical k c) (critical n c))
    {b : ℝ} (t : 0 < b) (a : b ≤ 1) :
    b * R * ‖dyn c i‖ ≤
      (1+b)^2 * (dist (critical i c) (critical n c) + b*R) * ‖dyn c n‖ := by
  have e : (quad c)^[n-i] (critical i c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
  obtain ⟨g,h,w⟩ := land p e v
  have f := radius_le (s _ (Nat.sub_le _ _)) h t a
  have j := h.slope Charts.center_mem
  rw [w] at f j
  rw [chain_rule l.le,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right f (norm_nonneg _))
  rw [mul_assoc,mul_comm ‖deriv g 0‖,j]

end
end MandelbrotArea.Periods.Renorm.Visits
