module

public import MandelbrotArea.HolonomyCover
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen

/-!
# Null-set invariance on arbitrary connected parameter domains
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {h : ℂ → ℂ → ℂ} {ι : Type}

variable {Z : Set ι} {F : ℂ → ι → ℂ}

/-- Relabel any bounded family of disjoint graphs by its values on
the starting slice. -/
private lemma relabel [Nonempty ι] (p : 0 < R) (v : y ∈ closedBall x (R/4))
    (d : ∀ i ∈ Z, AnalyticOnNhd ℂ (fun t ↦ F t i) (ball x R))
    (j : ∀ t ∈ ball x R, InjOn (F t) Z)
    (b : 0 ≤ B) (k : ∀ i ∈ Z, ∀ t ∈ ball x R, ‖F t i‖ ≤ B)
    (m : volume (F x '' Z) = 0) : volume (F y '' Z) = 0 := by
  let H := fun t z ↦ F t (invFunOn (F x) Z z)
  have h (t i) (l : i ∈ Z) : H t (F x i) = F t i :=
    congrArg (F t) ((j _ (mem_ball_self p)).leftInvOn_invFunOn l)
  have motion : BoundedHolomorphicMotion x R (F x '' Z) B H := by
    refine ⟨⟨p,?_,?_,?_⟩,b,?_⟩
    · rintro _ ⟨i,l,rfl⟩
      exact h _ _ l
    · rintro _ ⟨i,l,rfl⟩
      rw [show (fun t ↦ H t (F x i)) = (fun t ↦ F t i) from funext fun t ↦ h t i l]
      exact d i l
    · rintro t a _ ⟨i,r,rfl⟩ _ ⟨k,s,rfl⟩ e
      rw [h _ _ r,h _ _ s] at e
      exact congrArg (F x) (j t a r s e)
    rintro t a _ ⟨i,r,rfl⟩
    rw [h _ _ r]
    exact k i r t a
  apply measure_mono_null _ (motion.null_inner v Subset.rfl m)
  rintro _ ⟨i,l,rfl⟩
  exact ⟨_,mem_image_of_mem _ l,h y i l⟩

private lemma small_link [Nonempty ι] (p : 0 < R) (v : y ∈ closedBall x (R/4))
    (d : ∀ i ∈ Z, AnalyticOnNhd ℂ (fun t ↦ F t i) U)
    (j : ∀ t ∈ U, InjOn (F t) Z) (s : closedBall x R ⊆ U)
    (m : volume (F x '' Z) = 0) : volume (F y '' Z) = 0 := by
  let T := fun n : ℕ ↦ {i ∈ Z | ∀ t ∈ ball x R, ‖F t i‖ ≤ n}
  have r : Z ⊆ ⋃ n, T n := by
    intro i l
    obtain ⟨B,b⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn
      ((d i l).continuousOn.mono s)
    obtain ⟨n,w⟩ := exists_nat_gt B
    exact mem_iUnion.mpr ⟨n,l,fun t e ↦ (b t (ball_subset_closedBall e)).trans w.le⟩
  refine measure_mono_null (image_mono r) ?_
  rw [image_iUnion]
  apply measure_iUnion_null
  intro n
  have e : T n ⊆ Z := fun _ l ↦ l.1
  exact relabel p v (fun i l ↦ (d i (e l)).mono (ball_subset_closedBall.trans s))
    (fun t l ↦ (j t (s (ball_subset_closedBall l))).mono e)
    (Nat.cast_nonneg n) (fun _ l ↦ l.2) (measure_mono_null (image_mono e) m)

/-- **Lusin's N property in both directions for a holomorphic motion.**
On any open connected parameter domain, the union of an arbitrary
family of pairwise disjoint holomorphic graphs has a null slice at
one parameter if and only if it has a null slice at every parameter.
There are no boundedness or measurability hypotheses on the family. -/
public theorem null_slices (o : IsOpen U) (b : IsPreconnected U)
    (d : ∀ i ∈ Z, AnalyticOnNhd ℂ (fun t ↦ F t i) U)
    (j : ∀ t ∈ U, InjOn (F t) Z) (p : x ∈ U) (v : y ∈ U) :
    volume (F x '' Z) = 0 ↔ volume (F y '' Z) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl e => simp [Set.eq_empty_of_isEmpty Z]
  | inr n =>
    let P := fun t ↦ volume (F t '' Z) = 0
    refine b.induction₂ (fun a b ↦ P a ↔ P b) ?_
      (fun _ _ _ _ _ _ h k ↦ h.trans k) (fun _ _ _ _ h ↦ h.symm) p v
    intro a h
    obtain ⟨r,q,l⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds h)
    have t := half_pos q
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds a (show 0 < r/2/4 by positivity))] with z n
    have S : closedBall z (r/2) ⊆ U := by
      intro w e
      apply l
      rw [mem_closedBall]
      exact (dist_triangle w z a).trans (by linarith [mem_closedBall.mp e,mem_closedBall.mp n])
    have n' : a ∈ closedBall z (r/2/4) := by
      rw [mem_closedBall,dist_comm]
      exact mem_closedBall.mp n
    exact ⟨small_link t n d j ((closedBall_subset_closedBall (half_le_self q.le)).trans l),
      small_link t n' d j S⟩

/-- The image of any null subset under any parameter-to-parameter
holonomy is null, even if the motion was defined on a thin set. -/
public theorem HolomorphicMotion.holonomy_null (d : HolomorphicMotion c R X h)
    (p : a ∈ ball c R) (q : b ∈ ball c R) (m : E ⊆ h a '' X) (u : volume E = 0) :
    volume (holonomy h X a b '' E) = 0 := by
  let Z := X ∩ h a ⁻¹' E
  have l : h a '' Z ⊆ E := by rintro _ ⟨z,g,rfl⟩; exact g.2
  have r : holonomy h X a b '' E ⊆ h b '' Z := by
    rintro _ ⟨z,e,rfl⟩
    obtain ⟨i,k,rfl⟩ := m e
    exact ⟨i,⟨k,e⟩,(holonomy_apply d p k).symm⟩
  exact measure_mono_null r ((null_slices (F:=h) isOpen_ball (convex_ball _ _).isPreconnected
    (fun _ l ↦ d.analytic _ l.1) (fun t e ↦ (d.inj t e).mono (show Z ⊆ X from inter_subset_left))
      p q).mp (measure_mono_null l u))

end
end MandelbrotArea.Periods.Parapuzzle
