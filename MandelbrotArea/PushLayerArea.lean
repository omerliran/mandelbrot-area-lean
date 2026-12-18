module

public import MandelbrotArea.PushLayer
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Escaping disks from successive retreats have disjoint radial ranges
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

@[expose] public def region (c x : ℂ) (n : ℕ) (R r : ℝ) :=
  (ball x R \ ball x r) ∩ gone c n

@[expose] public def spent (c x : ℂ) (n : ℕ) (R r : ℝ) :=
  (512^2/π) * volume.real (region c x n R r)

public lemma spent_pos (c x : ℂ) (n : ℕ) (R r : ℝ) :
    0 ≤ spent c x n R r := mul_nonneg (by positivity) measureReal_nonneg

public lemma finite (c x : ℂ) (n : ℕ) (R r : ℝ) : volume (region c x n R r) ≠ ⊤ :=
  measure_ne_top_of_subset (show region c x n R r ⊆ ball x R from fun _ h ↦ h.1.1)
    measure_ball_lt_top.ne

public lemma credit (u : t ≤ R) (l : r ≤ t)
    (b : ball y ((t-r)/512) ⊆ ball x t \ ball x r)
    (h : ball y ((t-r)/512) ⊆ gone c n) :
    spent c x n R t + (t-r)^2 ≤ spent c x n R r := by
  have d : Disjoint (region c x n R t) (ball y ((t-r)/512)) :=
    disjoint_left.mpr fun _ v q ↦ v.1.2 (b q).1
  have k : region c x n R t ∪ ball y ((t-r)/512) ⊆ region c x n R r := by
    rintro _ (e|e)
    · exact ⟨⟨e.1.1,fun a ↦ e.1.2 (ball_subset_ball l a)⟩,e.2⟩
    exact ⟨⟨ball_subset_ball u (b e).1,(b e).2⟩,h e⟩
  have a := measureReal_mono k (finite _ _ _ _ _)
  rw [measureReal_union d measurableSet_ball (finite _ _ _ _ _) measure_ball_lt_top.ne,
    Univalent.Cut.ball_area y (by linarith)] at a
  unfold spent
  have o := Real.pi_pos
  field_simp
  linarith only [a]

public lemma persist (j : ‖c‖ ≤ 2) (l : m ≤ n)
    (h : 4 < ‖(quad c)^[m] z‖) : 4 < ‖(quad c)^[n] z‖ := by
  induction n,l using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    rw [iterate_succ_apply',quad]
    have e := norm_sub_norm_le ((quad c)^[i] z ^ 2) (-c)
    rw [norm_neg,norm_pow,sub_neg_eq_add] at e
    nlinarith

public theorem step (a₀ : ‖x‖ ≤ 3) (j : ‖c‖ ≤ 2) (k : m+1 ≤ n) (a : R ≤ 1) (l : t ≤ R)
    (p : 0 ≤ t) (b : BoundedAt c x m t) :
    ∃ r, 0 ≤ r ∧ r ≤ t ∧ BoundedAt c x (m+1) r ∧
      spent c x n R t + (t-r)^2 ≤ spent c x n R r := by
  rcases retreat (c:=x) t ((quad c)^[m+1]) with v|⟨r,u,d,w,y,e,q,h⟩
  · exact ⟨t,p,le_rfl,v,by simp⟩
  refine ⟨r,u,d.le,w,credit l d.le h ?_⟩
  intro z v
  have y := (h v).1
  have i := persist j k (b.next j (sub_pos.mpr d) q e v)
  refine ⟨mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [← dist_zero_right]
    exact (dist_triangle _ x _).trans_lt (by rw [dist_zero_right];linarith [mem_ball.mp y])
  exact fun f ↦ i.not_ge (mem_ball_zero_iff.mp f).le

end Layer

end
end MandelbrotArea.Periods.Pushforward
