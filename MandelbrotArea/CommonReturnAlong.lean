module

public import MandelbrotArea.CommonReturnBasic
import MandelbrotArea.ReturnFrameKernel
import MandelbrotArea.ReturnFrameImages
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Inverse coordinates and normalized returns at moving points
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {z : ℂ} {ψ φ f : ℂ → ℂ} {ι : Type*} {u : Ultrafilter ι}
  {P Q : ι → ℂ → ℂ} {X : ι → ℂ} {M : ι → ℕ}

/-- Every sufficiently late moving point is in its chart image.
Its inverse coordinate converges to the inverse in the limiting chart. -/
public theorem inverse_move (a : DiskMap ψ (ψ '' disk))
    (h : ∀ᶠ i in (u : Filter ι), DiskMap (P i) (P i '' disk))
    (c : TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk)
    (e : z ∈ ψ '' disk) (l : Tendsto X (u : Filter ι) (𝓝 z)) :
    (∀ᶠ i in (u : Filter ι), X i ∈ P i '' disk) ∧
      Tendsto (fun i => invFunOn (P i) disk (X i)) (u : Filter ι) (𝓝 (invFunOn ψ disk z)) := by
  let w := invFunOn ψ disk z
  have m : w ∈ disk := invFunOn_mem e
  have eq : ψ w = z := invFunOn_eq e
  have op : IsOpen disk := isOpen_ball
  have nu : ¬ ψ =ᶠ[𝓝 w] fun _ ↦ ψ w := by
    intro k
    have j : ∀ᶠ y in 𝓝[≠] w, y ∈ disk ∧ ψ y = ψ w :=
      ((op.eventually_mem m).and k).filter_mono nhdsWithin_le_nhds
    obtain ⟨y,⟨hy,ey⟩,ne⟩ := (j.and self_mem_nhdsWithin).exists
    exact ne (a.bij.injOn hy m ey)
  have keep (V : Set ℂ) (o : IsOpen V) (s : V ⊆ disk) (hw : w ∈ V) :
      ∀ᶠ i in (u : Filter ι), X i ∈ P i '' V := by
    obtain ⟨U,p,q⟩ := persistent_image o (a.analytic.mono s) (c.mono s)
      (h.mono fun _ b ↦ b.analytic.mono s) hw nu
    rw [eq] at p
    exact (q.and (l.eventually p)).mono fun _ j ↦ j.1 j.2
  refine ⟨keep disk op Subset.rfl m,Metric.tendsto_nhds.mpr ?_⟩
  intro ε ep
  filter_upwards [h,keep (disk ∩ ball w ε) (op.inter isOpen_ball) inter_subset_left
    ⟨m,mem_ball_self ep⟩] with i b k
  obtain ⟨y,⟨hy,ey⟩,r⟩ := k
  rw [← r,b.bij.invOn_invFunOn.1 hy]
  exact mem_ball.mp ey

/-- Convergence of the normalized returns on the limiting open source
follows from both chart limits by the squaring equation. -/
public theorem chart_along (a : DiskMap ψ (ψ '' disk)) (t : DiskMap φ (φ '' disk))
    (h : ∀ᶠ i in (u : Filter ι), Frame (M i) (X i) (P i) (Q i))
    (c : TendstoLocallyUniformlyOn P ψ (u : Filter ι) disk)
    (d : TendstoLocallyUniformlyOn Q φ (u : Filter ι) disk)
    (e : ∀ z ∈ disk, f (ψ z) = φ (z^2)) :
    Along u (fun i => normalized (M i) (X i)) f (ψ '' disk) := by
  intro z hz Z l
  obtain ⟨p,q⟩ := inverse_move a (h.mono fun _ k ↦ k.source) c hz l
  have j := chart_move t.analytic.continuousOn d (q.pow 2) (disk_square (invFunOn_mem hz))
  rw [← e _ (invFunOn_mem hz),invFunOn_eq hz] at j
  refine j.congr' ?_
  filter_upwards [h,p] with i b hi
  exact (b.equation _ (invFunOn_mem hi)).symm.trans (congrArg _ (invFunOn_eq hi))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
