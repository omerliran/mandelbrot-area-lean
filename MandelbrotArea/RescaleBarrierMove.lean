module

public import MandelbrotArea.RescaleBarrierSize
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Transporting the comparison through one disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

public lemma root (s : c ∉ attracting) (d : 0 < D) (l : 1 ≤ L) (v : dist c a ≤ L*D)
    (b : Nearest a (3*D) n Y) (m : x ∈ ball a (2*D)) (t : i ≤ n) :
    dist (Y x) x ≤ Punctures.cost 4 1 * (32*(L+2+1)*10^121)*‖critical i x‖^2 := by
  have w : clear x D (n+1) := fun z e ↦ b.free z (ball_subset_ball'
    (by linarith only [mem_ball.mp m] : D+dist x a ≤ 3*D) e)
  obtain ⟨z,⟨j,r,f⟩,o⟩ := earlier s d (by linarith only [l] : 1 ≤ L+2)
    (by linarith only [dist_triangle c a x,v,mem_ball.mp m,dist_comm a x]) w t
  have G : Core a (3*D) (2*D) D 4 := ⟨d,by linarith only,by linarith only⟩
  have p := mem_closedBall_self (x:=a) (show 0 ≤ 2*D by positivity)
  have q := ball_subset_closedBall m
  obtain ⟨Z,u,rfl⟩ := Punctures.extend b.free (G.inside q) (r.trans (Nat.le_succ _)) f
  obtain ⟨k,e,W⟩ := b.root
  have F := compare_roots b.free G e r W u p q le_rfl
    (by rw [one_mul];exact b.least _ ⟨_,r,u.ends _ (G.inside p)⟩)
  rw [mul_assoc]
  exact F.trans (mul_le_mul_of_nonneg_left o (zero_le_one.trans (cost_one le_rfl _)))

public theorem move (l : 1 ≤ L) (b : 1 ≤ B) :
    ∃ C : ℝ, B ≤ C ∧ ∀ {c a x : ℂ} {n i : ℕ} {D : ℝ}, c ∉ attracting → 0 < D →
      dist c a ≤ L*D → clear a (3*D) (n+1) → i ≤ n → AtScale a i n B →
      dist a x ≤ D → AtScale x i n C := by
  let V := Punctures.cost 4 1
  let H := V * (32*(L+2+1)*10^121)
  have k : 1 ≤ V := cost_one le_rfl _
  have q := one_pos.trans_le k
  have o : 0 < H := by unfold H; positivity
  have r : 1 < H*B+1 := lt_add_of_pos_left _ (by positivity)
  let C := Real.exp (2*Real.log (H*B+1)*1)*B
  have N : B ≤ C := le_mul_of_one_le_left (zero_le_one.trans b)
    (Real.one_le_exp_iff.mpr (by have := Real.log_nonneg r.le; positivity))
  refine ⟨C*V,N.trans (le_mul_of_one_le_right (by unfold C;positivity) k),?_⟩
  intro c a x n i D s d v w t h j
  obtain ⟨Y,g⟩ := nearest (by positivity : 0 < 3*D) w
  let F := fun z ↦ critical i z ^ 2 / (Y z-z)
  have u : ball a (2*D) ⊆ ball a (3*D) := ball_subset_ball (by linarith only [d])
  have A : AnalyticOnNhd ℂ F (ball a (2*D)) := fun z m ↦
    (((critical_entire i).analyticAt z).pow 2).div
      ((g.ana _ (u m)).sub analyticAt_id) (g.nonzero (u m))
  have U (z) (m : z ∈ ball a (2*D)) : 1 ≤ H*‖F z‖ := by
    unfold F
    rw [norm_div,norm_pow,← mul_div_assoc,le_div_iff₀ (norm_pos_iff.mpr (g.nonzero (u m))),
      one_mul,← dist_eq_norm]
    exact root s d l v g m t
  have W : ‖F a‖ ≤ B := by
    unfold F
    rw [norm_div,norm_pow,div_le_iff₀ (norm_pos_iff.mpr (g.nonzero (mem_ball_self g.pos))),
      ← dist_eq_norm]
    exact h _ g.member
  have X : x ∈ ball a (2*D) := mem_ball.mpr (by rw [dist_comm];linarith only [j,d])
  have J := Contacts.harnack (by positivity : 0 < 2*D) o r A U
    ((mul_le_mul_of_nonneg_left W o.le).trans (le_add_of_nonneg_right zero_le_one)) X
    (T:=1) (by linarith only [j])
  have M : ‖F x‖ ≤ C := J.trans (mul_le_mul_of_nonneg_left W (Real.exp_pos _).le)
  unfold F at M
  rw [norm_div,norm_pow,div_le_iff₀ (norm_pos_iff.mpr (g.nonzero (u X))),← dist_eq_norm] at M
  have G : Core a (3*D) (2*D) D 4 := ⟨d,by linarith only,by linarith only⟩
  rintro z ⟨i',b',v'⟩
  obtain ⟨Z,U',rfl⟩ := Punctures.extend w (u X) (b'.trans (Nat.le_succ _)) v'
  obtain ⟨k',e,W'⟩ := g.root
  have p := mem_closedBall_self (x:=a) (show 0 ≤ 2*D by positivity)
  have J' := compare_roots w G e b' W' U' p (ball_subset_closedBall X) le_rfl
    (by rw [one_mul];exact g.least _ ⟨_,b',U'.ends _ (G.inside p)⟩)
  rw [mul_assoc]
  exact M.trans (mul_le_mul_of_nonneg_left J' (by unfold C;positivity))

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
