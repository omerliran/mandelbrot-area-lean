module

public import MandelbrotArea.FirstVisitLoss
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
A strong contraction can only land near an earlier critical value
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

public lemma orbit_frontier (s : InfiniteReturns c) (n : ℕ) :
    critical n c ∈ frontier (body c) := by
  have j := s.exceptional_mem.1
  refine ⟨subset_closure ((Recurrence.region j).orbit n),fun t ↦ (Contraction.value_boundary s).2 ?_⟩
  have k := (entire c n).continuous.continuousAt (x:=c)
  rw [ContinuousAt,← critical_eq] at k
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (k (mem_interior_iff_mem_nhds.mp t)) ?_)
  intro z a
  have l := (body_iff j).mp (show point c z n ∈ body c from a)
  rw [value_iter] at l
  exact (body_iff j).mpr ((value_le c z).eq_or_lt.resolve_right fun r ↦
    (pow_lt_one₀ (value_pos c z).le r (show (2:ℕ)^n ≠ 0 by positivity)).ne l)

public lemma land (p : 0 < R) (y : (quad c)^[q] x = z)
    (h : ∀ i < q, R ≤ dist (critical i c) z) :
    ∃ g, Pullback c z q R g ∧ g 0 = x := by
  let F := fun w : ℂ ↦ z + (R:ℂ)*w
  have a : AnalyticOnNhd ℂ F disk := fun _ _ ↦
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have o (i) (l : i < q) : critical i c ∉ F '' disk := by
    rintro ⟨w,v,t⟩
    have b := h i l
    rw [← t,dist_eq_norm] at b
    unfold F at b
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at b
    exact b.not_gt (mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp v))
  obtain ⟨b,d,u,e⟩ := ReturnJet.regular_lift a o le_rfl
    (show (quad c)^[q] x = F 0 by simp [F,y])
  exact ⟨b,⟨p,d,e⟩,u⟩

public lemma cannot_enclose (j : c ∈ M) (s : z ∈ frontier (body c)) (u : 0 < q)
    (h : Pullback c z q R g) : ‖deriv g 0‖ ≤ 4*(dist (g 0) z + R) := by
  by_contra! e
  apply no_trap_at j s h.pos u
  intro w v
  have b : w ∈ ball (g 0) (‖deriv g 0‖/4) := mem_ball.mpr (by
    linarith only [mem_closedBall.mp v,e,dist_triangle_right w (g 0) z])
  obtain ⟨x,m,rfl⟩ := koebe_quarter h.ana h.inj b
  rw [h.solves _ m,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]
  exact (mul_lt_of_lt_one_right h.pos (mem_ball_zero_iff.mp m)).le

/-- A disk about the landing point free of the critical values for q steps
forces a lower bound on the derivative of the whole segment. -/
public theorem enclosure (s : InfiniteReturns c) (u : 0 < q) (p : 0 < R)
    (y : (quad c)^[q] x = critical n c)
    (h : ∀ i < q, R ≤ dist (critical i c) (critical n c)) :
    R ≤ 4 * (dist x (critical n c) + R) * ‖mulAt c x q‖ := by
  obtain ⟨g,a,t⟩ := land p y h
  have b := cannot_enclose s.exceptional_mem.1 (orbit_frontier s n) u a
  have d := a.slope Charts.center_mem
  rw [t] at b d
  rw [mul_comm] at d
  exact d.ge.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))

end
end MandelbrotArea.Periods.Renorm.Visits
