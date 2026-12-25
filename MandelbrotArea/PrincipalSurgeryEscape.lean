module

public import MandelbrotArea.LittleBoundaryConstant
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
# The exterior escape estimate recovers the entire filled-set image
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Gluing
open Motion MomentDbar Outside Rim Renorm Renorm.Julia

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

/-- The untruncated definition is useful for disconnected filled sets. -/
@[expose] public def boundedSet (w : ℂ) :=
  {z : ℂ | ∃ R : ℝ, ∀ i : ℕ, ‖(quad w)^[i] z‖ ≤ R}

public lemma boundedSet_eq (h : w ∈ M) : boundedSet w = body w := by
  ext z
  exact ⟨fun ⟨_,k⟩ ↦ Tip.bounded_of h k,fun k ↦ ⟨2,k⟩⟩

public lemma forward (j : z ∈ boundedSet w) : quad w z ∈ boundedSet w := by
  obtain ⟨R,b⟩ := j
  exact ⟨R,fun i ↦ b (i+1)⟩

/-- The exterior marking increases by at least one at every subsequent
time. A bounded straightened orbit cannot have entered the exterior. -/
public lemma no_escape {Φ : ℂ → ℂ} (d : Continuous Φ)
    (l : ∀ z ∉ S, ∃ y ∉ S, H y = quad w (H z) ∧ ‖Φ z‖ + 1 ≤ ‖Φ y‖)
    (b : H x ∈ boundedSet w) : x ∈ S := by
  by_contra e
  have h (i : ℕ) : ∃ z ∉ S, H z = (quad w)^[i] (H x) ∧ (i:ℝ) ≤ ‖Φ z‖ := by
    induction i with
    | zero => exact ⟨x,e,rfl,by simp⟩
    | succ i ih =>
      obtain ⟨z,j,t,r⟩ := ih
      obtain ⟨y,k,s,u⟩ := l z j
      exact ⟨y,k,by rw [s,t,iterate_succ_apply'],by push_cast; linarith⟩
  obtain ⟨R,a⟩ := b
  obtain ⟨B,m⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image
    (d.comp H.symm.continuous).norm.continuousOn
  obtain ⟨i,k⟩ := exists_nat_gt B
  obtain ⟨z,_,t,u⟩ := h i
  have v : ‖Φ z‖ ≤ B := m ⟨H z,mem_closedBall_zero_iff.mpr (t.symm ▸ a i),
    by simp⟩
  exact k.not_ge (u.trans v)

public theorem image_eq {Φ : ℂ → ℂ} (cp : IsCompact (filled f U))
    (l : filled f U ⊆ S) (j : S ⊆ U) (q : ∀ z ∈ S, H (f z) = quad w (H z))
    (d : Continuous Φ)
    (t : ∀ z ∉ S, ∃ y ∉ S, H y = quad w (H z) ∧ ‖Φ z‖ + 1 ≤ ‖Φ y‖) :
    H '' filled f U = boundedSet w := by
  apply Subset.antisymm
  · rintro _ ⟨x,e,rfl⟩
    obtain ⟨B,b⟩ := (cp.image H.continuous).isBounded.exists_norm_le
    have u (i : ℕ) : f^[i] x ∈ filled f U := by
      intro m
      rw [← iterate_add_apply]
      exact e _
    have a (i : ℕ) : H (f^[i] x) = (quad w)^[i] (H x) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply',iterate_succ_apply',q _ (l (u i)),ih]
    exact ⟨B,fun i ↦ b _ ⟨_,u i,a i⟩⟩
  intro y r
  obtain ⟨x,rfl⟩ := H.surjective y
  have s (i : ℕ) : H (f^[i] x) ∈ boundedSet w := by
    induction i with
    | zero => exact r
    | succ i ih =>
      rw [iterate_succ_apply',q _ (no_escape d t ih)]
      exact forward ih
  exact ⟨x,fun i ↦ j (no_escape d t (s i)),rfl⟩

/-- The chart statement used for both connected and disconnected maps. -/
public structure Principal (f : ℂ → ℂ) (U : Set ℂ) (w : ℂ) (H : ℂ ≃ₜ ℂ) : Prop where
  zero : H 0 = 0
  principal : PrincipalOn H (filled f U)
  conformal : DifferentiableOn ℂ H (interior (filled f U))
  near : ∃ D : Set ℂ, IsOpen D ∧ filled f U ⊆ D ∧ D ⊆ U ∧
    ∀ z ∈ D, H (f z) = quad w (H z)
  image : H '' filled f U = boundedSet w

public lemma Principal.critical (s : Principal f U w H) :
    w ∈ M ↔ (0:ℂ) ∈ filled f U := by
  change (0:ℂ) ∈ boundedSet w ↔ _
  rw [← s.image]
  have e : H 0 ∈ H '' filled f U ↔ (0:ℂ) ∈ filled f U := H.injective.mem_set_image
  rwa [s.zero] at e

public lemma Principal.chart (s : Principal f U w H) (j : w ∈ M) :
    Chart f (filled f U) w H := by
  obtain ⟨D,o,l,_,q⟩ := s.near
  exact ⟨s.principal,s.image.trans (boundedSet_eq j),s.conformal,D,o,l,q⟩

public lemma Principal.straight (l : closure (source n U V c) ⊆ U)
    (s : QuadraticLike ((quad c)^[n]) (source n U V c) V)
    (j : (0:ℂ) ∈ little n U V c)
    (k : Principal ((quad c)^[n]) (source n U V c) w H) : Straight n U V c w :=
  ⟨l,s,j,k.critical.mpr j,H,k.chart (k.critical.mpr j)⟩

public lemma supported_integrable (h : MemLp f 2 volume)
    (l : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → f z = 0) :
    Integrable f volume := by
  have i := (h.locallyIntegrable (by norm_num)).integrableOn_isCompact
    (isCompact_closedBall (0:ℂ) R)
  apply (i.integrable_indicator measurableSet_closedBall).congr
  filter_upwards [l] with z s
  by_cases b : z ∈ closedBall (0:ℂ) R
  · exact indicator_of_mem b _
  rw [indicator_of_notMem b,s b]

end Gluing
end
end MandelbrotArea.Periods.Parapuzzle
