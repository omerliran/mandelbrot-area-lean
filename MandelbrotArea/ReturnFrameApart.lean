module

public import MandelbrotArea.ReturnFrameBasic
import MandelbrotArea.ReturnFrameImages
import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Analysis.Complex.Basic

/-!
# Persistence of disjoint orbit images on smaller disks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {x : ℂ} {r σ : ℝ} {ψ φ : ℂ → ℂ}
  {ι : Type*} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

private theorem hit_limit (u : Ultrafilter ι) (m i : ℕ) (v : dyn x m ≠ 0)
    (l : Tendsto X (u : Filter ι) (𝓝 x)) (a : ContinuousOn ψ disk)
    (c : TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk) (p : r < 1) {Z : ι → ℂ}
    (h : ∀ᶠ e in (u : Filter ι), Z e ∈
      (quad (X e))^[i] '' (physical m (X e) '' (P e '' ball 0 r))) :
    ∃ z ∈ (quad x)^[i] '' (physical m x '' (ψ '' disk)), Tendsto Z (u : Filter ι) (𝓝 z) := by
  simp only [image_image] at h ⊢
  let Y := fun e ↦ invFunOn (fun w ↦ (quad (X e))^[i] (physical m (X e) (P e w)))
    (ball 0 r) (Z e)
  have mem : closedBall (0 : ℂ) r ∈ u.map Y :=
    Ultrafilter.mem_map.mpr (h.mono fun _ k ↦ ball_subset_closedBall (invFunOn_mem k))
  obtain ⟨y, hy, lim⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ mem
  rw [Ultrafilter.coe_map] at lim
  have t : Tendsto Y (u : Filter ι) (𝓝 y) := lim
  have d : y ∈ disk := closedBall_subset_ball p hy
  have it (j : ℕ) : Tendsto (fun e ↦ (quad (X e))^[j] (physical m (X e) (P e (Y e))))
      (u : Filter ι) (𝓝 ((quad x)^[j] (physical m x (ψ y)))) := by
    induction j with
    | zero => exact (chart_move a c t d).div (dyn_tendsto m l) v
    | succ j ih =>
      simp only [iterate_succ_apply', quad]
      exact (ih.pow 2).add l
  exact ⟨_, mem_image_of_mem _ d, (it i).congr' (h.mono fun _ k ↦ invFunOn_eq k)⟩

private theorem common_point {u : Ultrafilter ι} {A B : ι → Set ℂ}
    (bad : ¬ ∀ᶠ e in (u : Filter ι), Disjoint (A e) (B e)) :
    ∃ Z : ι → ℂ, ∀ᶠ e in (u : Filter ι), Z e ∈ A e ∧ Z e ∈ B e :=
  ⟨fun e ↦ Classical.epsilon fun z ↦ z ∈ A e ∧ z ∈ B e,
    (Ultrafilter.eventually_not.mpr bad).mono fun _ k ↦
      Classical.epsilon_spec (Set.not_disjoint_iff.mp k)⟩

/-- Disjoint orbit images at the limit stay disjoint on any two fixed smaller disks. -/
public theorem fixed_apart (u : Ultrafilter ι) (m i j : ℕ) (v : dyn x m ≠ 0)
    (l : Tendsto X (u : Filter ι) (𝓝 x)) (a : ContinuousOn ψ disk) (b : ContinuousOn φ disk)
    (c : TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk)
    (d : TendstoLocallyUniformlyOn Q φ (u : Filter ι) disk) (p : r < 1) (q : σ < 1)
    (s : Disjoint ((quad x)^[i] '' (physical m x '' (ψ '' disk)))
      ((quad x)^[j] '' (physical m x '' (φ '' disk)))) :
    ∀ᶠ e in (u : Filter ι), Disjoint
      ((quad (X e))^[i] '' (physical m (X e) '' (P e '' ball 0 r)))
      ((quad (X e))^[j] '' (physical m (X e) '' (Q e '' ball 0 σ))) := by
  by_contra bad
  obtain ⟨Z, h⟩ := common_point bad
  obtain ⟨z, hz, tz⟩ := hit_limit (Z := Z) u m i v l a c p (h.mono fun _ k ↦ k.1)
  obtain ⟨w, hw, tw⟩ := hit_limit (Z := Z) u m j v l b d q (h.mono fun _ k ↦ k.2)
  exact Set.disjoint_left.mp s hz ((tendsto_nhds_unique tw tz) ▸ hw)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
