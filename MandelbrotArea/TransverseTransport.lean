module

public import MandelbrotArea.TransverseSelect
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
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Choose

/-!
# Transfer of null preimage germs across the entire interpolation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open DiskIndex

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- A null preimage germ at a single source point. -/
@[expose] public def NullAt (f : ℂ → ℂ) (T : Set ℂ) (x : ℂ) : Prop :=
  ∃ S ∈ 𝓝 x, volume (S ∩ f ⁻¹' T) = 0

public lemma NullAt.mono (h : NullAt f T x) (e : S ⊆ T) : NullAt f S x := by
  obtain ⟨A,b,c⟩ := h
  exact ⟨A,b,measure_mono_null (inter_subset_inter_right A (preimage_mono e)) c⟩

public lemma Axis.link (l : Axis F U V E x w) (m : T ⊆ E)
    (u : IsOpen S) (b₀ : IsPreconnected S) (i : S ⊆ U)
    (d : closedBall x r ⊆ V) (p : 0 < r) (q : 0 < δ)
    (h : ∀ s ∈ S, ∀ v ∈ ball w δ ∩ E, ∃! z, z ∈ closedBall x r ∧ F s z = v)
    (α : a ∈ S) (β : b ∈ S) (t : NullAt (F a) T x) : NullAt (F b) T x := by
  obtain ⟨D,k,g⟩ := t
  have o := l.confine (a:=a) (w:=w) (i α) (isCompact_closedBall x r) d
    (isOpen_interior (s:=D)) (fun y e z ↦ by
      have j := (h _ α _ ⟨mem_ball_self q,l.value⟩).unique ⟨e,z⟩
        ⟨mem_closedBall_self p.le,l.mark _ (i α)⟩
      rw [j]
      exact mem_interior_iff_mem_nhds.mpr k)
  have v : ∀ᶠ z in 𝓝 w, ∀ y ∈ closedBall x r, F a y = z → y ∈ interior D :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually o
  obtain ⟨ε,e,z⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds w q) v)
  let J := ball w ε ∩ T
  have y : J ⊆ ball w δ ∩ E := fun _ t ↦ ⟨(z t.1).1,m t.2⟩
  have j : volume (closedBall x r ∩ F b ⁻¹' J) = 0 := by
    apply (l.inverse_slices u b₀ i d p (y.trans inter_subset_right)
      (fun _ t _ s ↦ h _ t _ (y s)) α β).mp
    apply measure_mono_null _ g
    intro s m
    exact ⟨interior_subset ((z m.2.1).2 s m.1 rfl),m.2.2⟩
  have a₀ := (l.slice (i β)).continuousAt (l.domain.mem_nhds l.point)
  have b₁ : ball w ε ∈ 𝓝 (F b x) := by rw [l.mark _ (i β)]; exact ball_mem_nhds _ e
  refine ⟨closedBall x r ∩ F b ⁻¹' ball w ε,inter_mem (closedBall_mem_nhds _ p)
    (a₀.preimage_mem_nhds b₁),measure_mono_null ?_ j⟩
  exact fun _ t ↦ ⟨t.1.1,t.1.2,t.2⟩

/-- Nullity propagates along the whole interpolation between any two
simple endpoints. Intermediate slices may have tangencies or be constant. -/
public theorem Axis.transfer (l : Axis F U V E x w) (k : IsPreconnected U)
    (m : T ⊆ E) (o : a ∈ U) (v : Order (fun z ↦ F a z - w) x 1)
    (j : b ∈ U) (e : Order (fun z ↦ F b z - w) x 1) :
    NullAt (F a) T x ↔ NullAt (F b) T x := by
  let L := fun s ↦ NullAt (F s) T x
  refine (l.simple_region k o v).induction₂ (fun s t ↦ L s ↔ L t) ?_
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) ⟨o,v⟩ ⟨j,e⟩
  intro s h
  obtain ⟨r,p,i,δ,q,b,t⟩ := l.tube_at h.1 l.point h.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s q)] with z d
  exact ⟨l.link m isOpen_ball (convex_ball _ _).isPreconnected b i p q t (mem_ball_self q) d,
    l.link m isOpen_ball (convex_ball _ _).isPreconnected b i p q t d (mem_ball_self q)⟩

end
end MandelbrotArea.Periods.Parapuzzle
