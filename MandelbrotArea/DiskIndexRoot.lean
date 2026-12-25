module

public import MandelbrotArea.DiskIndexCenters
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
# A lower bound by taking a continuous root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- A continuous local root, of degree one. No algebraic preparation
or regularity away from the center is needed. -/
public theorem Power.root (l : Power f x n (closedBall x r \ {x}))
    (e : f x = 0) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∃ g : ℂ → ℂ, ContinuousOn g (closedBall x r) ∧ (∀ z ∈ closedBall x r, g z ^ n = f z) ∧
      g x = 0 ∧ Power g x 1 (closedBall x r \ {x}) := by
  obtain ⟨L,d,h⟩ := l
  let g := fun z ↦ (z-x)*Complex.exp (L z / (n:ℂ))
  have b : g x = 0 := by simp [g]
  have a (z) (m : z ∈ closedBall x r) : g z ^ n = f z := by
    by_cases i : z = x
    · rw [i,b,zero_pow q.ne',e]
    rw [h z ⟨m,i⟩]
    unfold g
    rw [mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.ne')]
  have v : Power g x 1 (closedBall x r \ {x}) :=
    ⟨_,d.div_const (n:ℂ),fun _ _ ↦ by simp [g]⟩
  refine ⟨g,?_,a,b,v⟩
  intro y m
  by_cases u : y = x
  · subst y
    rw [Metric.continuousWithinAt_iff]
    intro ε p
    obtain ⟨δ,t,j⟩ := Metric.continuousWithinAt_iff.mp (c _ m) (ε^n) (pow_pos p _)
    refine ⟨δ,t,fun z h i ↦ ?_⟩
    have w := j h i
    rw [b,dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) p.le q.ne',← norm_pow,a z h]
    rwa [e,dist_zero_right] at w
  exact (v.continuous y ⟨m,u⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds u)))

public lemma Power.covers (l : Power (fun z ↦ f z - w) x n (sphere x r))
    (p : 0 < r) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∀ᶠ v in 𝓝 w, ∃ y ∈ ball x r, f y = v := by
  filter_upwards [l.nearby p (c.mono sphere_subset_closedBall)] with v o
  obtain ⟨y,m,e⟩ := o.exists_root p q (c.sub continuousOn_const)
  exact ⟨y,m,sub_eq_zero.mp e⟩

/-- Every nearby nonzero target has at least n distinct solutions
when the local index is n. The result also applies to targets outside
the selected locus. -/
public theorem Power.lower_bound (l : Power f x n (closedBall x r \ {x}))
    (e : f x = 0) (p : 0 < r) (q : 0 < n) (c : ContinuousOn f (closedBall x r)) :
    ∀ᶠ v in 𝓝 (0:ℂ), v ≠ 0 → ∀ s : Finset ℂ,
      (∀ z ∈ ball x r, f z = v → z ∈ s) → n ≤ s.card := by
  obtain ⟨g,a,b,_,j⟩ := l.root e q c
  have h : Power (fun z ↦ g z - 0) x 1 (sphere x r) := by
    simp only [sub_zero]
    exact j.mono (fun z m ↦ ⟨sphere_subset_closedBall m,sphere_ne p m⟩)
  obtain ⟨δ,d,t⟩ := Metric.mem_nhds_iff.mp (h.covers p one_pos a)
  filter_upwards [ball_mem_nhds (0:ℂ) (pow_pos d n)] with v m i s u
  rw [mem_ball,dist_zero_right] at m
  let A := Polynomial.nthRootsFinset n (1:ℂ)
  let w := Complex.exp (Complex.log v / n)
  have o : w^n = v := by
    unfold w
    rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.ne'),Complex.exp_log i]
  have j (ζ) (l : ζ ∈ A) : (w*ζ)^n = v := by
    rw [mul_pow,o,(Polynomial.mem_nthRootsFinset q _).mp l,mul_one]
  have k (ζ) (l : ζ ∈ A) : ∃ y ∈ ball x r, g y = w*ζ := by
    apply t
    rw [mem_ball,dist_zero_right,← pow_lt_pow_iff_left₀ (norm_nonneg _) d.le q.ne',
      ← norm_pow,j _ l]
    exact m
  choose! Y B H using k
  have F : MapsTo Y (A:Set ℂ) (s:Set ℂ) := by
    intro ζ l
    apply u _ (B _ l)
    rw [← b _ (ball_subset_closedBall (B _ l)),H _ l,j _ l]
  have J : InjOn Y (A:Set ℂ) := by
    intro z h y k r
    apply mul_left_cancel₀ (Complex.exp_ne_zero (Complex.log v / n))
    exact (H z h).symm.trans ((congrArg g r).trans (H y k))
  exact (Complex.isPrimitiveRoot_exp n q.ne').card_nthRootsFinset.ge.trans
    (Finset.card_le_card_of_injOn _ F J)

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
