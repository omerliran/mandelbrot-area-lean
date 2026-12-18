module

public import MandelbrotArea.SurgeryTailMean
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
# Tail constraints cannot persist on a fixed disk at the frontier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

open Renorm.Visits

/-- Connecting c to a center forces crossing the actual frontier of M,
even if c could lie in a nonhyperbolic interior component. -/
public lemma crosses (u : c ∉ attracting) (w : IsPreconnected E)
    (b : (central V).val ∈ E) (l : c ∈ E) :
    (E ∩ frontier MandelbrotArea.M).Nonempty := by
  have v : frontier V.val ⊆ frontier MandelbrotArea.M := by
    simpa only [central_spec] using ReturnRatio.component_frontier (central V)
  have s := component_open V.property
  by_contra h
  have a (x) (e : x ∈ E) (g : x ∈ closure V.val) : x ∈ V.val := by
    by_contra k
    exact h ⟨_,e,v ⟨g,fun i ↦ k (interior_subset i)⟩⟩
  have q : E ⊆ V.val ∪ (closure V.val)ᶜ :=
    fun x m ↦ or_iff_not_imp_right.mpr (fun d ↦ a _ m (not_not.mp d))
  have r : c ∈ (closure V.val)ᶜ := fun d ↦ outside_component u V (a _ l d)
  obtain ⟨_,_,m,n⟩ := w _ _ s isClosed_closure.isOpen_compl q
    ⟨_,b,Dirichlet.center_in V⟩ ⟨_,l,r⟩
  exact n (subset_closure m)

public lemma large_tail (e : z ∉ MandelbrotArea.M) (b : 1 ≤ B) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, B^n < ‖tail n j z‖ := by
  have k := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [LocalSize.geometric_large e (show 1 ≤ 2*B by linarith),
    k.eventually_ge_atTop ‖dyn z j‖,eventually_ge_atTop j] with n h d u
  have t := zero_lt_one.trans_le b
  rw [tail_eq u z,norm_mul,mul_pow] at h
  by_contra! y
  exact h.not_ge (mul_le_mul d y (norm_nonneg _) (by positivity))

public lemma exterior (u : x ∈ frontier MandelbrotArea.M) (e : 0 < ε) :
    ∃ z ∉ MandelbrotArea.M, dist z x < ε := by
  by_contra! y
  exact u.2 (mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨ε,e,fun z m ↦ by
      by_contra k
      exact (mem_ball.mp m).not_ge (y z k)⟩))

/-- At late times, every tail with bounded starting index is large
somewhere on every fixed-radius disk centered at the frontier. -/
public theorem frontier_escape (b : 1 ≤ B) (d : 0 < r) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ frontier MandelbrotArea.M,
      ∃ z ∈ ball x r, ∀ j < k, B^n < ‖tail n j z‖ := by
  have cp : IsCompact MandelbrotArea.M := by
    rw [M_eq_multibrot]
    exact isCompact_multibrot
  have t := cp.of_isClosed_subset isClosed_frontier cp.isClosed.frontier_subset
  obtain ⟨s,q⟩ := t.elim_finite_subcover
    (fun x : ↑(frontier MandelbrotArea.M) ↦ ball x.val (r/2)) (fun _ ↦ isOpen_ball)
    (fun x y ↦ mem_iUnion.mpr ⟨⟨x,y⟩,mem_ball_self (half_pos d)⟩)
  choose z p h using fun x : ↑(frontier MandelbrotArea.M) ↦ exterior x.property (half_pos d)
  have w (x) : ∀ᶠ n : ℕ in atTop, ∀ j < k, B^n < ‖tail n j (z x)‖ :=
    (eventually_all_finite (finite_Iio k)).mpr fun j _ ↦ large_tail (p x) b j
  filter_upwards [(eventually_all_finset s).mpr fun x _ ↦ w x] with n y x a
  obtain ⟨u,m,g⟩ := mem_iUnion₂.mp (q a)
  refine ⟨z u,mem_ball.mpr ?_,y u m⟩
  linarith only [dist_triangle_right (z u) x u.val,h u,mem_ball.mp g]

end
end MandelbrotArea.Periods.Surgery
