module

public import MandelbrotArea.BoundaryHits
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage along arbitrary prescribed sets of periods

In any countable collection of increasing sequences of periods,
the best distance to the center relative to its inradius gets
arbitrarily close to one along each sequence at a generic boundary
point. The set so obtained can still have area zero.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.BoundaryCoverage
noncomputable section


open ReturnRatio ReturnJet

variable {f : ℕ → ℕ} {d : ℕ → ℝ} {x : Edge}

@[expose] public def tail (f : ℕ → ℕ) (d : ℕ → ℝ) (k : ℕ) : Set Edge :=
  ⋃ i : ℕ, visits d (f (i+k))

public theorem open_tail (f : ℕ → ℕ) (d : ℕ → ℝ) (k : ℕ) : IsOpen (tail f d k) :=
  isOpen_iUnion fun _ ↦ open_visits _ _

public theorem dense_tail (m : StrictMono f) (p : ∀ n, 0 < d n) (k : ℕ) :
    Dense (tail f d k) := by
  intro x
  refine Metric.mem_closure_iff.mpr fun r hr ↦ ?_
  obtain ⟨i,h⟩ := ((m.tendsto_atTop.comp (tendsto_add_atTop_nat k)).eventually
    (eventual_hits p hr)).exists
  obtain ⟨y,u,b⟩ := h x
  exact ⟨y,mem_iUnion.mpr ⟨i,u⟩,b⟩

public theorem often {x : Edge} (h : ∀ k, x ∈ tail f d k) :
    ∃ᶠ i in atTop, x ∈ visits d (f i) := by
  refine frequently_atTop.mpr fun k ↦ ?_
  obtain ⟨i,b⟩ := mem_iUnion.mp (h k)
  exact ⟨i+k,by omega,b⟩

public theorem covered (m : StrictMono f) (p : ∀ n, 0 < d n) (u : ∀ n, d n ≤ 1)
    (h : ∃ᶠ i in atTop, x ∈ visits d (f i)) : Ample x.val := by
  obtain ⟨q,j,t⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose b v l using fun n ↦ t n
  have e : Injective b := fun i k a ↦
    j.injective (m.injective ((v i).symm.trans ((congrArg index a).trans (v k))))
  refine ample_of_scores (componentOf ∘ b) (center_bijection.injective.comp e)
    (show 0 < (2:ℝ)^2 by norm_num) fun n ↦ ?_
  exact (score_near (p _) (l n)).le.trans ((pow_le_pow_left₀ (by have := p (f (q n)); positivity)
    (show 1+d (f (q n)) ≤ 2 by linarith [u (f (q n))]) _).trans
    (le_mul_of_one_le_right (by norm_num) (by simp)))

@[expose] public def allHits (f : ℕ → ℕ → ℕ) (d : ℕ → ℕ → ℝ) : Set Edge :=
  ⋂ j : ℕ, ⋂ k : ℕ, tail (f j) (d j) k

public theorem rich {f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℝ} (m : ∀ j, StrictMono (f j))
    (p : ∀ j n, 0 < d j n) :
    IsGδ (allHits f d) ∧ Dense (allHits f d) := by
  let : CompleteSpace Edge := isClosed_frontier.isComplete.completeSpace_coe
  refine ⟨.iInter fun _ ↦ .iInter fun _ ↦ (open_tail _ _ _).isGδ,?_⟩
  have a (j) := dense_iInter_of_isOpen (open_tail (f j) (d j)) (dense_tail (m j) (p j))
  exact dense_of_mem_residual ((countable_iInter_mem.mpr fun j ↦
    residual_of_dense_Gδ (.iInter fun _ ↦ (open_tail _ _ _).isGδ) (a j)))

public theorem allHits.visits_all {f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℝ}
    (h : x ∈ allHits f d) (j : ℕ) : ∃ᶠ i in atTop, x ∈ visits (d j) (f j i) :=
  often (mem_iInter.mp (mem_iInter.mp h j))

public theorem allHits.null {f : ℕ → ℕ → ℕ} {d : ℕ → ℕ → ℝ} (m : ∀ j, StrictMono (f j))
    (p : ∀ j n, 0 < d j n) (u : ∀ j n, d j n ≤ 1) :
    volume (Subtype.val '' allHits f d) = 0 := by
  refine measure_mono_null ?_ ample_null
  rintro _ ⟨z,h,rfl⟩
  exact ⟨(frontier_subset z.property).1,covered (m 0) (p 0) (u 0) (allHits.visits_all h 0)⟩

end
end MandelbrotArea.Periods.BoundaryCoverage
