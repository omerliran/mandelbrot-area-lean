module

public import MandelbrotArea.DiskIndexRemove
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Choose

/-!
# The positive degree sum controls the number of distinct points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

@[expose] public def Positive (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ n > 0, Order f x n

public lemma finite_zeros (k : IsCompact S) (c : ContinuousOn f S)
    (h : ∀ x ∈ S, f x = 0 → ∀ᶠ z in 𝓝 x, f z = 0 → z = x) :
    (S ∩ f ⁻¹' {0}).Finite := by
  refine (k.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed k.isClosed isClosed_singleton)
    inter_subset_left).finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro y m
  obtain ⟨u,v,p,q⟩ := _root_.mem_nhds_iff.mp (h y m.1 m.2)
  exact ⟨u,p,Subset.antisymm (fun z e ↦ v e.1 e.2.2) (singleton_subset_iff.mpr ⟨q,m⟩)⟩

/-- Count a discrete fiber with positive local indices. The bound on the
number of distinct points is sharp only for simple points. -/
public theorem count (p : 0 < r) (c : ContinuousOn f (closedBall x r))
    (b : ∀ z ∈ sphere x r, f z ≠ 0)
    (h : ∀ z ∈ closedBall x r, f z = 0 → Positive f z) :
    ∃ (n : ℕ) (s : Finset ℂ), Power f x n (sphere x r) ∧
      (∀ z, z ∈ s ↔ z ∈ closedBall x r ∧ f z = 0) ∧
      s.card ≤ n ∧ (n ≤ s.card → ∀ z ∈ s, Order f z 1) := by
  have u (z) (a : z ∈ closedBall x r) (e : f z = 0) := (h z a e).choose_spec.2.isolate
  have t := finite_zeros (isCompact_closedBall _ _) c u
  let s := t.toFinset
  have j (z) : z ∈ s ↔ z ∈ closedBall x r ∧ f z = 0 := t.mem_toFinset
  have i (z) (v : z ∈ s) : ∃ m > 0, Order f z m := h _ ((j z).mp v).1 ((j z).mp v).2
  choose! d l o using i
  have g (z) (v : z ∈ s) : z ∈ ball x r := by
    obtain ⟨m,e⟩ := (j z).mp v
    exact mem_ball.mpr ((mem_closedBall.mp m).lt_of_ne fun k ↦ b z (mem_sphere.mpr k) e)
  have a : ∑ _z ∈ s, (1:ℕ) = s.card := by simp
  have q (z) (m : z ∈ s) : 1 ≤ d z := l _ m
  refine ⟨_,s,power_sum p c s d g (fun z m e ↦ (j z).mpr ⟨m,e⟩) o,j,
    a ▸ Finset.sum_le_sum q,?_⟩
  intro w z v
  have e : d z = 1 := by
    by_contra ne
    have lt := Finset.sum_lt_sum q ⟨z,v,(q z v).lt_of_ne (Ne.symm ne)⟩
    exact (not_lt.mpr w) (a ▸ lt)
  exact e ▸ o z v

public lemma Power.single (l : Power f x 1 (sphere x r)) (p : 0 < r)
    (c : ContinuousOn f (closedBall x r))
    (h : ∀ z ∈ closedBall x r, f z = 0 → Positive f z) :
    ∃! z, z ∈ closedBall x r ∧ f z = 0 := by
  obtain ⟨n,s,q,j,u,_⟩ := count p c (fun _ e ↦ l.nonzero e (sphere_ne p e)) h
  obtain ⟨z,m,e⟩ := l.exists_root p one_pos c
  have a := (j z).mpr ⟨ball_subset_closedBall m,e⟩
  refine ⟨z,(j z).mp a,fun y w ↦ ?_⟩
  exact Finset.card_le_one.mp (u.trans_eq (q.unique l p)) y ((j y).mpr w) z a

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
