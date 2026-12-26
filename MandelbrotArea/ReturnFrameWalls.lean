module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameApart

/-!
# Separation of all intermediate images in a moving tower

Only the two limiting images need to lie in the corresponding frame
domains. Work on smaller disks and combine the finitely many levels.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

public theorem tower_persists (u : Ultrafilter ι) (h : Frame m x ψ φ)
    (p : r < 1) (q : σ < 1) (l : Tendsto X (u : Filter ι) (𝓝 x))
    (a : ContinuousOn g disk) (s : g '' disk ⊆ ψ '' disk)
    (b : ContinuousOn f disk) (t : f '' disk ⊆ φ '' disk)
    (c : TendstoLocallyUniformlyOn P g (u : Filter ι) disk)
    (d : TendstoLocallyUniformlyOn Q f (u : Filter ι) disk) :
    ∀ᶠ e in (u : Filter ι),
      (∀ i j : ℕ, 0 < i → i < j → j ≤ m →
        Disjoint ((quad (X e))^[i] '' (physical m (X e) '' (P e '' ball 0 r)))
          ((quad (X e))^[j] '' (physical m (X e) '' (P e '' ball 0 r)))) ∧
      ∀ i : ℕ, 0 < i → i ≤ m →
        Disjoint ((quad (X e))^[i] '' (physical m (X e) '' (P e '' ball 0 r)))
          (physical m (X e) '' (Q e '' ball 0 σ)) := by
  let A (e : ι) (i : ℕ) := (quad (X e))^[i] '' (physical m (X e) '' (P e '' ball 0 r))
  have levels : ∀ᶠ e in (u : Filter ι), ∀ i ∈ Ioc 0 m, ∀ j ∈ Ioc i m,
      Disjoint (A e i) (A e j) := by
    refine (eventually_all_finite (finite_Ioc 0 m)).mpr fun i hi ↦
      (eventually_all_finite (finite_Ioc i m)).mpr fun j hj ↦ ?_
    exact fixed_apart u m i j h.ne l a a c c p p
      ((h.tower i j hi.1 hj.1 hj.2).mono (image_mono (image_mono s)) (image_mono (image_mono s)))
  have outer : ∀ᶠ e in (u : Filter ι), ∀ i ∈ Ioc 0 m,
      Disjoint (A e i) (physical m (X e) '' (Q e '' ball 0 σ)) := by
    refine (eventually_all_finite (finite_Ioc 0 m)).mpr fun i hi ↦ ?_
    have v := (h.outside i hi.1 hi.2).mono (image_mono (image_mono s)) (image_mono t)
    simpa only [A,iterate_zero,image_id] using
      fixed_apart u m i 0 h.ne l a b c d p q (by simpa only [iterate_zero,image_id] using v)
  filter_upwards [levels,outer] with e w y
  exact ⟨fun i j hi hj hm ↦ w i ⟨hi,hj.le.trans hm⟩ j ⟨hj,hm⟩,
    fun i hi hm ↦ y i ⟨hi,hm⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
