module

public import MandelbrotArea.BoundaryTrailBasic
import MandelbrotArea.BoundaryTrailInner
import MandelbrotArea.BoundaryTrailMove
import MandelbrotArea.CommonReturnTrailGlue
import MandelbrotArea.ReturnFrameClosed

/-!
# Paths to the early marks avoiding the last mark

The exit bound gives one cut depth that omits the last mark for every
weak frame. A deeper cut joins the same endpoints inside both choices
of the shallower cut, by the uniform finite overlap of the frames.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i k J : ℕ} {S : Set ℂ} {x : ℂ} {ψ φ g : ℂ → ℂ} {b : Sizes}

private def secondChoices (b : Sizes) (m n J i : ℕ) (x : ℂ) : Set C(I,ℂ) :=
  {γ | ∃ ψ φ, Weak b m n x ψ φ ∧
    γ ∈ trails 0 ((mark m i).eval x) (cut m x (ψ '' disk) J)}

private lemma second_disk (h : Weak b m n x ψ φ) (q : i+J < n) :
    Round (cut m x (ψ '' disk) J) ∧ 0 ∈ cut m x (ψ '' disk) J ∧
      (mark m i).eval x ∈ cut m x (ψ '' disk) J := by
  refine ⟨h.inner.cut_round h.base.ne ?_,?_,(cut_mark h.base.ne).mpr ?_⟩
  · exact fun j _ t => image_mono b.inner_disk (h.early j (by omega))
  · exact fun j t => h.long j (by omega)
  exact fun j t => image_mono b.inner_disk (h.early (i+j) (by omega))

private lemma second_avoid (h : Weak b m n x ψ φ) (e : Exits m n J x ψ) :
    cut m x (ψ '' disk) J ⊆ {z | z ≠ (mark m n).eval x} := by
  obtain ⟨t,ht,w⟩ := e
  rintro _ hz rfl
  exact w ((cut_mark h.base.ne).mp hz t ht)

private lemma second_cover
    (w : survives m x ψ k ⊆ connectedComponentIn (ψ '' disk ∩ g '' disk) 0) :
    cut m x (ψ '' disk) (k+J) ⊆ cut m x (ψ '' disk) J ∩ cut m x (g '' disk) J := by
  intro z hz
  refine ⟨cut_mono Subset.rfl (by omega) hz,?_⟩
  intro j hj
  have p : (normalized m x)^[j] z ∈ survives m x ψ k := by
    intro l hl
    rw [← iterate_add_apply]
    exact hz _ (by omega)
  exact (connectedComponentIn_subset _ _ (w p)).2

private lemma second_persists (q : i+J < n) (h : ∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ) :
    Persists S (fun _ => 0) (mark m i).eval (secondChoices b m n J i) := by
  intro x _ u hs l
  choose! P Q e using h
  have t : ∀ᶠ y in (u : Filter ℂ), y ∈ S := hs
  have v := t.mono fun y hy => e y hy
  obtain ⟨ψ,φ,w,c,_⟩ := weak_limit u (X := id) (tendsto_id.mono_right l) v
  obtain ⟨d,z,a⟩ := second_disk w q
  obtain ⟨γ,k,_⟩ := d.path z a
  have moving := cut_move u l w.base.ne w.base.source
    (v.mono fun _ r => r.base.source) c (r := 1) le_rfl k
  refine ⟨γ,⟨ψ,φ,w,k⟩,?_⟩
  filter_upwards [v,moving] with y y₁ y₂
  exact ⟨P y,Q y,y₁,y₂⟩

/-- After a uniform depth every mark in the first half admits a locally
transportable path from zero avoiding the last mark. -/
public theorem second_paths (b : Sizes) (J : ℕ) :
    ∃ k : ℕ, ∀ {m n : ℕ} {S : Set ℂ}, k ≤ n →
      (∀ x ∈ S, ∃ ψ φ, Weak b m n x ψ φ) →
      (∀ x ∈ S, Stops b m n J x) →
      ∀ i < n, i*2 ≤ n → RatioCarry S (mark m i).eval (mark m n).eval := by
  obtain ⟨k,_,hc⟩ := common_depth b
  refine ⟨2*(k+J)+1,?_⟩
  intro m n S q h v i _ hi
  have t : i+J < n := by omega
  refine ratio_carry (second_persists t h) (mark m i).continuous (mark m n).continuous ?_ ?_
  · intro x hx
    obtain ⟨ψ,φ,w⟩ := h x hx
    obtain ⟨d,z,a⟩ := second_disk w t
    obtain ⟨γ,s,_⟩ := d.path z a
    exact ⟨γ,ψ,φ,w,s⟩
  rintro x hx γ ⟨ψ,φ,w,s⟩ η ⟨g,f,u,p⟩
  obtain ⟨d,z,a⟩ := second_disk w (i := i) (J := k+J) (by omega)
  have sub := second_cover (J := J) (hc m n (by omega) x ψ φ g f w u)
  have shared := d.connected.subset_connectedComponentIn a sub z
  exact (second_disk w t).1.bridge (second_disk u t).1
    (second_avoid w (v x hx ψ φ w)) (second_avoid u (v x hx g f u)) shared s p

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
