module

public import MandelbrotArea.SurgeryCollapse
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
# Uniform shrinkage of derivative tail disks over the frontier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

@[expose] public def narrow (t : ℝ) (f : ℂ → ℂ) (x : ℂ) := f (t*x)

public lemma scale_ball (v : 0 < t) (m : x ∈ ball (0:ℂ) 1) :
    (t:ℂ)*x ∈ ball (0:ℂ) t := by
  rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg v.le]
  exact mul_lt_of_lt_one_right v (mem_ball_zero_iff.mp m)

public lemma unscale (v : 0 < t) (h : ‖w‖ ≤ s) : ‖w/(t:ℂ)‖ ≤ s/t := by
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg v.le]
  exact div_le_div_of_nonneg_right h v.le

public lemma narrow_eval (v : 0 < t) (f : ℂ → ℂ) (w : ℂ) :
    narrow t f (w/(t:ℂ)) = f w := by
  rw [narrow,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr v.ne')]

public lemma diskAt.narrowed (h : diskAt f c n B) (v : 0 < t) (l : t ≤ 1) :
    diskAt (narrow t f) c n B := by
  have r : MapsTo (fun z : ℂ ↦ (t:ℂ)*z) (ball 0 1) (ball 0 1) :=
    fun _ m ↦ ball_subset_ball l (scale_ball v m)
  have e : Injective (fun z : ℂ ↦ (t:ℂ)*z) :=
    fun _ _ y ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr v.ne') y
  refine ⟨fun z m ↦ (h.analytic _ (r m)).comp (analyticAt_const.mul analyticAt_id),
    h.2.1.comp e.injOn r,?_,h.2.2.2.comp r⟩
  simp [narrow,h.2.2.1]

/-- A compact subdisk must have small parameter diameter uniformly over
all frontier points as the length grows. -/
public theorem frontier_small (b : 1 ≤ B) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ frontier MandelbrotArea.M, ∀ f, diskAt f c n B →
      ∀ w, ‖w‖ ≤ s → dist (f w) c < ε := by
  obtain ⟨δ,v,o⟩ := image_or_small (show 0 < B+2 by positivity) p d e
  filter_upwards [frontier_escape b v 1,eventually_ge_atTop 1] with n a l c h f t
  have q := o f t.1 (fun z m ↦ t.phases b (show 0 < n from l) (mem_ball_zero_iff.mp m))
  rw [t.2.2.1] at q
  refine q.resolve_left ?_
  intro u
  obtain ⟨y,m,w⟩ := a c h
  obtain ⟨z,r,rfl⟩ := u m
  have j : B ≤ B^n := by simpa only [pow_one] using pow_le_pow_right₀ b l
  exact (w 0 (by simp)).not_ge ((t.tails (Nat.zero_le _) (mem_ball_zero_iff.mp r)).trans j)

public theorem frontier_phases (u : InfiniteReturns c) (a : c ∈ frontier MandelbrotArea.M)
    (b : 1 ≤ B) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f, diskAt f c n B → ∀ j ≤ n,
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  let t := (1+s)/2
  have l : s < t := by unfold t; linarith
  have v := p.trans_lt l
  have y : t < 1 := by unfold t; linarith
  obtain ⟨η,q,h⟩ := phases_small u b (div_nonneg p v.le) ((div_lt_one v).mpr l) e
  filter_upwards [frontier_small b v.le y q] with n g f k j m w x
  have r : MapsTo (narrow t f) (ball 0 1) (ball c η) :=
    fun _ z ↦ mem_ball.mpr (g c a f k _ (mem_ball_zero_iff.mp (scale_ball v z)).le)
  simpa only [narrow_eval v] using h n _ (k.narrowed v y.le) r j m _ (unscale v x)

end
end MandelbrotArea.Periods.Surgery
