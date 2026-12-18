module

public import MandelbrotArea.SurgerySeparation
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
# The tower itinerary persists along all sufficiently close finite orbits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

/-- A uniform tolerance for the specified period and source. -/
public structure Buffer (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  period_pos' : 0 < q
  gap : ∀ i j, dist (point c 0 i) (point c 0 j) < 3*δ → i%q = j%q
  stays : thickening δ (filled ((quad c)^[q]) U) ⊆ U

public theorem buffer (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ δ, Buffer c q U δ := by
  obtain ⟨ε,e,h⟩ := separation u a
  obtain ⟨η,l,m⟩ := a.restriction.compact.exists_thickening_subset_open
    a.restriction.open_source (fun x k ↦ k 0)
  let δ := min η (min 1 (ε/3))
  have p : δ ≤ ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,(min_le_right _ _).trans (min_le_left _ _),
    a.pos,fun i j v ↦ h _ _ (v.trans_le (by linarith)),?_⟩
  intro x y
  obtain ⟨z,k,t⟩ := mem_thickening_iff.mp y
  exact m (mem_thickening_iff.mpr ⟨z,k,t.trans_le (min_le_left _ _)⟩)

namespace Buffer

variable (buf : Buffer c q U δ)
include buf

public lemma matching (h : tracks c x n δ) (t : tracks c y m δ)
    (p : i ≤ n+1) (r : j ≤ m+1) (l : dist (point x 0 i) (point y 0 j) < δ) :
    i%q = j%q := by
  apply buf.gap
  linarith only [h i p,t j r,l,dist_triangle (point c 0 i) (point x 0 i) (point c 0 j),
    dist_comm (point c 0 i) (point x 0 i),dist_triangle (point x 0 i) (point y 0 j) (point c 0 j)]

public lemma divides (h : tracks c x n δ) (p : i ≤ n+1) (v : ‖point x 0 i‖ < δ) : q ∣ i := by
  have l := buf.matching h h p (Nat.zero_le _) (by
    simpa only [point,iterate_zero_apply,dist_zero_right] using v)
  exact Nat.dvd_of_mod_eq_zero (l.trans (Nat.zero_mod _))

public lemma protects (h : tracks c x n δ) (p : i ≤ n) (v : ¬ q ∣ i+1) :
    δ ≤ ‖critical i x‖ := by
  by_contra! d
  exact v (buf.divides h (Nat.succ_le_succ p) (by rw [point,zero_start]; exact d))

public lemma center_divides (h : tracks c (central V).val n δ) (p : period V ≤ n+1) :
    q ∣ period V := by
  apply buf.divides h p
  have z : point (central V).val 0 (period V) = 0 := by
    have l := period_pos V
    conv_lhs => rw [show period V=period V-1+1 by omega,point,zero_start]
    exact (Visits.central_hit V).hit
  rw [z,norm_zero]
  exact buf.pos

public lemma source (a : Level c q U W) (h : tracks c x n δ)
    (p : m*q ≤ n+1) : point x 0 (m*q) ∈ U :=
  buf.stays (mem_thickening_iff.mpr ⟨_,a.multiple m,h _ p⟩)

end Buffer

end Tower

end
end MandelbrotArea.Periods.Surgery
