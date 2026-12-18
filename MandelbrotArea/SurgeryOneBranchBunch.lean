module

public import MandelbrotArea.SurgeryOneBranchPilot
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# One bounded ratio controls the peer count even if later centers are closer
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OneBranch

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity


public lemma Stage.first_only (V₀ : Stage c H m δ) : Younger.Only c H δ 0 := by
  intro G v l
  rw [Nat.add_zero] at v
  by_contra e
  have b : (central G).val ∈ ball c ((1+δ)*dist c (central H).val) := by
    rwa [mem_ball,dist_comm]
  exact V₀.initial _ b _ (by have := period_pos G; omega) (central_hit G).hit

public theorem bunch (p : 0 < δ) (b : 0 < C) (k : 0 < K) :
    ∃ n : ℕ, ∀ {c H m}, c ∉ attracting → Stage c H m δ →
      Bound c H m δ K C → Bunch c H (δ/4) n := by
  let η := (1+δ/4)/(1+δ/2)
  have o : 0 ≤ η := by unfold η; positivity
  have j : η < 1 := (div_lt_one (by positivity)).mpr (by linarith only [p])
  obtain ⟨M,h⟩ := Younger.number k b o j
  refine ⟨M,?_⟩
  rintro c H m s U₀ ⟨i,l,g,y,v,t⟩
  let d := dist c (central H).val
  have e : 0 < d := center_dist_pos s H
  let R := (1+δ/2)*d
  have r : 0 < R := by unfold R; positivity
  have a : closedBall c R ⊆ ball c ((1+δ)*d) :=
    closedBall_subset_ball (by unfold R; linarith only [mul_pos p e])
  have w : Cloud c H 0 δ 0 := ⟨period_pos H,U₀.first,U₀.initial,fun _ l ↦ (Nat.not_lt_zero _ l).elim⟩
  apply w.bunch s p
  let F := fun x ↦ (critical (period H) x-x)/(g x-x)
  have f : AnalyticOnNhd ℂ F (closedBall c R) := fun x b ↦
    (((critical_entire _).analyticAt x).sub analyticAt_id).div
      ((y.ana _ (a b)).sub analyticAt_id) (U₀.nz l y (a b))
  have z (x) (b : x ∈ closedBall c R) :
      ‖F x‖ = dist (critical (period H) x) x / dist (g x) x := by
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_div _ _
  have u (x) (b : x ∈ closedBall c R) : 0 < dist (g x) x :=
    dist_pos.mpr (sub_ne_zero.mp (U₀.nz l y (a b)))
  apply h r f
  · intro x m
    have b := sphere_subset_closedBall m
    rw [z x b,div_le_iff₀ (u x b)]
    exact t _ b
  · have b := mem_closedBall_self (x:=c) r.le
    rwa [z c b,← mul_div_assoc,le_div_iff₀ (u c b),one_mul]
  · intro G v
    obtain ⟨j,t⟩ := Circuit.mem_near.mp v
    have r := U₀.first_only G j (t.trans_lt (mul_lt_mul_of_pos_right (by linarith only [p]) e))
    unfold F
    rw [← r,← Nat.sub_add_cancel (period_pos G),critical_eq,iterate_succ_apply',quad,
      ← critical_eq,(central_hit G).hit,zero_pow (by decide : 2 ≠ 0),zero_add,sub_self,zero_div]
  intro G v
  rw [show η*R = (1+δ/4)*d by unfold η R; field_simp]
  exact (Circuit.mem_near.mp v).2

end OneBranch

end
end MandelbrotArea.Periods.Surgery
