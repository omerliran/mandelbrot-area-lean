module

public import MandelbrotArea.SurgeryProlong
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
# Uniform orbit continuity on disks with a single scalar derivative bound
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Slope

/-- Neither injectivity nor a bound on any proper tail is needed.
The estimate includes an arbitrary fixed number of future phases. -/
public theorem variation (u : InfiniteReturns c) (b : 1 ≤ B) (L : ℕ)
    (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (f : ℂ → ℂ), AnalyticOnNhd ℂ f (ball 0 1) →
      f 0 = c → MapsTo f (ball 0 1) (ball c η) →
      (∀ z ∈ ball (0:ℂ) 1, ‖dyn (f z) n‖ ≤ B) → ∀ j ≤ n+L,
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  obtain ⟨δ,v,o⟩ := image_or_small (by norm_num : (0:ℝ) < 6) p d e
  obtain ⟨η,N,t,k⟩ := uniform_targets u.exceptional_mem.1 v 6
  obtain ⟨r,l,g⟩ := all u b (L+N)
  refine ⟨min η r,lt_min t l,fun n f a h y u₀ j m ↦ ?_⟩
  have z (w) (b : w ∈ ball (0:ℂ) 1) := g _ (ball_subset_ball (min_le_right _ _) (y b)) n (u₀ w b)
  have w := o (fun z ↦ critical j (f z))
    (fun z m ↦ ((critical_entire j).analyticAt _).comp (a z m))
    (fun x b ↦ (z x b j (by omega)).le)
  simp only [h] at w
  refine w.resolve_left ?_
  intro q
  obtain ⟨x,v,i,hi,r₀⟩ := k _ (Visits.orbit_frontier u j)
  obtain ⟨w,d,rfl⟩ := q v
  have l₀ := r₀ _ (ball_subset_ball (min_le_left _ _) (y d))
  rw [point_critical] at l₀
  exact l₀.asymm (z w d _ (by omega))

/-- Any analytic parameter disk centered at c inside the scalar
sublevel of D_n. -/
@[expose] public def domain (c : ℂ) (n : ℕ) (B : ℝ) (f : ℂ → ℂ) :=
  AnalyticOnNhd ℂ f (ball 0 1) ∧ f 0 = c ∧ ∀ z ∈ ball (0:ℂ) 1, ‖dyn (f z) n‖ ≤ B

public lemma domain.narrowed (h : domain c n B f) (v : 0 < t) (l : t ≤ 1) :
    domain c n B (narrow t f) := by
  have r : MapsTo (fun z : ℂ ↦ (t:ℂ)*z) (ball 0 1) (ball 0 1) :=
    fun _ m ↦ ball_subset_ball l (scale_ball v m)
  refine ⟨fun z m ↦ (h.1 _ (r m)).comp (analyticAt_const.mul analyticAt_id),
    by simp [narrow,h.2.1],fun z m ↦ h.2.2 _ (r m)⟩

public theorem parameter_near (b : 1 ≤ B) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ frontier MandelbrotArea.M, ∀ f, domain c n B f →
      ∀ w, ‖w‖ ≤ s → dist (f w) c < ε := by
  obtain ⟨δ,v,o⟩ := image_or_small (show 0 < B+2 by positivity) p d e
  filter_upwards [frontier_escape b v 1,eventually_ge_atTop 1] with n a l c h f t
  have q : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ B+2 := by
    intro z m
    rcases le_total ‖f z‖ 2 with i|i
    · linarith
    exact ((Visits.Sublevel.far_deriv i l).trans (t.2.2 z m)).trans (by linarith)
  have k := o f t.1 q
  rw [t.2.1] at k
  refine k.resolve_left ?_
  intro u
  obtain ⟨y,m,w⟩ := a c h
  obtain ⟨z,r,rfl⟩ := u m
  have j : B ≤ B^n := by simpa only [pow_one] using pow_le_pow_right₀ b l
  have y₀ := w 0 (by simp)
  rw [tail_zero] at y₀
  exact y₀.not_ge ((t.2.2 z r).trans j)

public theorem frontier_variation (u : InfiniteReturns c) (h : c ∈ frontier MandelbrotArea.M)
    (b : 1 ≤ B) (L : ℕ) (p : 0 ≤ s) (d : s < 1) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f, domain c n B f → ∀ j ≤ n+L,
      ∀ w, ‖w‖ ≤ s → dist (critical j (f w)) (critical j c) < ε := by
  let t := (1+s)/2
  have l : s < t := by unfold t; linarith
  have v := p.trans_lt l
  have y : t < 1 := by unfold t; linarith
  obtain ⟨η,q,k⟩ := variation u b L (div_nonneg p v.le) ((div_lt_one v).mpr l) e
  filter_upwards [parameter_near b v.le y q] with n g f a j m w x
  have r : MapsTo (narrow t f) (ball 0 1) (ball c η) :=
    fun _ z ↦ mem_ball.mpr (g c h f a _ (mem_ball_zero_iff.mp (scale_ball v z)).le)
  have z := a.narrowed v y.le
  simpa only [narrow_eval v] using k n _ z.1 z.2.1 r z.2.2 j m _ (unscale v x)

end Slope

end
end MandelbrotArea.Periods.Surgery
