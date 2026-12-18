module

public import MandelbrotArea.SurgeryBlocks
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
# Any compact part of a disk meeting the frontier must shrink
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

@[expose] public def frontierCross (f : ℂ → ℂ) (s : ℝ) :=
  ∃ z, ‖z‖ ≤ s ∧ f z ∈ frontier MandelbrotArea.M

public lemma frontierCross.mono (a : frontierCross f s) (l : s ≤ t) : frontierCross f t := by
  obtain ⟨z,p,b⟩ := a
  exact ⟨z,p.trans l,b⟩

public lemma diskAt.frontierCross_of_zero (t : diskAt f c n B) (u : c ∉ attracting)
    (a : ‖w‖ ≤ s) (d : s < 1) (h : dyn (f w) n = 0) : frontierCross f s := by
  obtain ⟨V,y,_⟩ := center_of_vanishing h
  have k := (convex_closedBall _ _).isPreconnected.image f
    (t.1.continuousOn.mono (closedBall_subset_ball d))
  obtain ⟨_,⟨z,m,rfl⟩,g⟩ := crosses (V:=V) u k
    ⟨w,mem_closedBall_zero_iff.mpr a,y.symm⟩
    ⟨0,mem_closedBall_self ((norm_nonneg _).trans a),t.2.2.1⟩
  exact ⟨z,mem_closedBall_zero_iff.mp m,g⟩

public theorem frontierCross_small (b : 1 ≤ B) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : ℂ) (f : ℂ → ℂ), diskAt f c n B → frontierCross f s →
      ∀ w, ‖w‖ ≤ s → dist (f w) c < ε := by
  have p := thickness_pos d
  filter_upwards [frontier_escape b (mul_pos p e) 1,eventually_ge_atTop 1] with n h l c f t a w q
  obtain ⟨z,u,v⟩ := a
  obtain ⟨y,m,r⟩ := h _ v
  by_contra! k
  have i := chart_thick t.1 t.2.1 q u d
  rw [t.2.2.1] at i
  obtain ⟨x,j,rfl⟩ := i (ball_subset_ball (mul_le_mul_of_nonneg_left k p.le) m)
  have g : B ≤ B^n := by simpa only [pow_one] using pow_le_pow_right₀ b l
  exact (r 0 (by simp)).not_ge ((t.tails (Nat.zero_le _)
    ((mem_ball_zero_iff.mp j).trans (by linarith))).trans g)

public theorem frontierCross_tracks (u : InfiniteReturns c) (b : 1 ≤ B)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f, diskAt f c n B → frontierCross f s →
      ∀ w, ‖w‖ ≤ s → Tower.tracks c (f w) n ε := by
  let t := (1+s)/2
  have l : s < t := by unfold t; linarith
  have v := p.trans_lt l
  have y : t < 1 := by unfold t; linarith
  obtain ⟨η,q,h⟩ := phases_small u b (div_nonneg p v.le) ((div_lt_one v).mpr l) e
  filter_upwards [frontierCross_small b y q] with n g f k a w x
  have r : MapsTo (narrow t f) (ball 0 1) (ball c η) :=
    fun _ z ↦ mem_ball.mpr (g c f k (a.mono l.le) _ (mem_ball_zero_iff.mp (scale_ball v z)).le)
  apply Tower.tracks.of_phases e
  intro j m
  simpa only [narrow_eval v] using h n _ (k.narrowed v y.le) r j m _ (unscale v x)

end
end MandelbrotArea.Periods.Surgery
