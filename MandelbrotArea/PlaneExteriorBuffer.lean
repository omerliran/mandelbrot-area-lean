module

public import MandelbrotArea.PlaneExteriorDynamics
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


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

/-!
# A one-return buffer test transports the exact little filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Outside
open Motion Renorm Renorm.Julia Renorm.Access
open RiemannSphere OneDimension
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}

/-- Source determined by the two fixed open sets in the local straightening problem. -/
@[expose] public def source (n : ℕ) (U V : Set ℂ) (c : ℂ) :=
  U ∩ (quad c)^[n] ⁻¹' V

@[expose] public def little (n : ℕ) (U V : Set ℂ) (c : ℂ) :=
  filled ((quad c)^[n]) (source n U V c)

public lemma stays (j : closure U ⊆ V) :
    z ∈ little n U V c ↔ ∀ i : ℕ, ((quad c)^[n])^[i] z ∈ U := by
  refine ⟨fun h i ↦ (h i).1,fun h i ↦ ⟨h i,?_⟩⟩
  exact j (subset_closure (by simpa only [iterate_succ_apply'] using h (i+1)))

/-- A point and its return cannot both be in the closed buffer if the
point is on its boundary. -/
public lemma buffer (d : Continuous f) (o : IsOpen V) (j : closure U ⊆ V)
    (k : closure (U ∩ f ⁻¹' V) ⊆ U)
    (l : z ∈ closure U) (r : f z ∈ closure U) : z ∈ U := by
  apply k
  rw [inter_comm]
  exact (o.preimage d).inter_closure ⟨j r,l⟩

public lemma Disk.test (h : Disk a R) (o : IsOpen U) (d : Continuous f)
    (k : ∀ z ∈ closure U, f z ∈ closure U → z ∈ U) :
    ∀ᶠ c in 𝓝 a, ∀ z ∈ body a,
      (z ∈ U ∧ move a c z ∈ U) ∨ (z ∉ U ∧ move a c z ∉ U) ∨
      (f z ∉ U ∧ move a c (f z) ∉ U) := by
  apply DiskIndex.tube (body_compact h.center)
  intro z _
  have u (g : ℂ → ℂ) (t : Continuous g) (W : Set ℂ) (w : IsOpen W) (l : g z ∈ W) :
      ∀ᶠ p : ℂ × ℂ in 𝓝 (a,z), g p.2 ∈ W ∧ move a p.1 (g p.2) ∈ W := by
    have v := (t.comp continuous_snd).continuousAt (x := (a,z))
    have b := (h.joint (mem_ball_self h.pos) (g z)).comp
      (f:=fun p : ℂ × ℂ ↦ (p.1,g p.2)) (continuousAt_fst.prodMk v)
    exact (v.eventually (w.eventually_mem l)).and
      (b.eventually (w.eventually_mem (by simpa only [comp_apply,h.start] using l)))
  by_cases l : z ∈ closure U
  · by_cases r : f z ∈ closure U
    · exact (u id continuous_id U o (k z l r)).mono fun _ m ↦ Or.inl m
    exact (u f d (closure U)ᶜ isClosed_closure.isOpen_compl r).mono fun _ m ↦
      Or.inr (Or.inr ⟨fun x ↦ m.1 (subset_closure x),fun x ↦ m.2 (subset_closure x)⟩)
  exact (u id continuous_id (closure U)ᶜ isClosed_closure.isOpen_compl l).mono fun _ m ↦
    Or.inr (Or.inl ⟨fun x ↦ m.1 (subset_closure x),fun x ↦ m.2 (subset_closure x)⟩)

public lemma Disk.transport (h : Disk a R) (j : closure U ⊆ V)
    (t : c ∈ ball a R) (l : x ∈ body a)
    (k : ∀ z ∈ body a,
      (z ∈ U ∧ move a c z ∈ U) ∨ (z ∉ U ∧ move a c z ∉ U) ∨
      ((quad a)^[n] z ∉ U ∧ move a c ((quad a)^[n] z) ∉ U)) :
    move a c x ∈ little n U V c ↔ x ∈ little n U V a := by
  have b (i : ℕ) : ((quad a)^[n])^[i] x ∈ body a := by
    rw [← iterate_mul]
    exact Tip.bounded.advance l _
  have q := (h.conjugates t).iterate_right n
  rw [stays j,stays j]
  constructor
  · intro g i
    have w (m) : move a c (((quad a)^[n])^[m] x) ∈ U := by
      rw [q.iterate_right m x]; exact g m
    rcases k _ (b i) with v|v|v
    · exact v.1
    · exact (v.2 (w i)).elim
    · exact (v.2 (by simpa only [iterate_succ_apply'] using w (i+1))).elim
  intro g i
  rw [← q.iterate_right i x]
  rcases k _ (b i) with v|v|v
  · exact v.2
  · exact (v.1 (g i)).elim
  · exact (v.1 (by simpa only [iterate_succ_apply'] using g (i+1))).elim

public theorem Disk.return_sets (h : Disk a R) (p : 0 < n) (o : IsOpen U)
    (v : IsOpen V) (j : closure U ⊆ V) (k : closure (source n U V a) ⊆ U)
    (s : QuadraticLike ((quad a)^[n]) (source n U V a) V) :
    ∀ᶠ c in 𝓝 a, ∀ H : ℂ ≃ₜ ℂ, (H : ℂ → ℂ) = move a c →
      QuadraticLike ((quad c)^[n]) (source n U V c) V →
      H '' little n U V a = little n U V c := by
  have d : Continuous ((quad a)^[n]) :=
    (show Continuous (quad a) from (continuous_id.pow 2).add continuous_const).iterate _
  filter_upwards [h.test o d (fun _ ↦ buffer d v j k),ball_mem_nhds a h.pos] with c e t
  intro H m b
  refine Subset.antisymm (image_subset_iff.mpr fun x l ↦ ?_) ?_
  · rw [mem_preimage,m]
    exact (h.transport j t (little_subset p h.center s l) e).mpr l
  · intro y u
    obtain ⟨x,rfl⟩ := H.surjective y
    rw [m] at u
    have r := (h.body_iff t x).mp (little_subset p (h.sub t) b u)
    exact ⟨x,(h.transport j t r e).mp u,rfl⟩

/-- Global conjugacy along the given family. Only the two endpoints
need the hypothesis about periodic cycles. The bound is uniform. -/
public theorem nearby (p : 0 < n) (o : IsOpen U) (v : IsOpen V)
    (j : closure U ⊆ V) (k : closure (source n U V a) ⊆ U)
    (s : QuadraticLike ((quad a)^[n]) (source n U V a) V)
    (d : ∀ᶠ c in 𝓝 a, c ∈ M) (e : Repelling a) :
    ∃ B : ℝ, ∀ᶠ c in 𝓝 a, Repelling c →
      QuadraticLike ((quad c)^[n]) (source n U V c) V →
      ∃ H : ℂ ≃ₜ ℂ, Joined H ∧ (∀ z, ‖H z - z‖ ≤ B) ∧
        Semiconj H (quad a) (quad c) ∧
        (∀ z, z ∉ body a → DifferentiableAt ℂ H z) ∧
        H '' little n U V a = little n U V c := by
  obtain ⟨R,r,l⟩ := Metric.mem_nhds_iff.mp d
  have h := disk r l e
  obtain ⟨B,b⟩ := h.displacement
  refine ⟨B,?_⟩
  filter_upwards [ball_mem_nhds a (half_pos r),h.return_sets p o v j k s] with c u m
  intro q t
  have g := ball_subset_ball (half_le_self r.le) u
  obtain ⟨H,w⟩ := h.homeo u q
  refine ⟨H,h.joined g w,?_,?_,?_,m H w t⟩
  · rw [w]; exact b c g
  · rw [w]; exact h.conjugates g
  · rw [w]; exact h.exterior g

end Outside
end
end MandelbrotArea.Periods.Parapuzzle
