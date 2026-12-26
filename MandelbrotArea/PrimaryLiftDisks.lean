module

public import MandelbrotArea.PrimaryLiftBasic
import MandelbrotArea.DiskSystemNest
import MandelbrotArea.TargetChart
import MandelbrotArea.SquaringChart
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Open disks at every primary residue

An open, injective disk chart preserves the interior of every subset of
its domain. Transport the charts of the successive layer interiors by
the inverse target chart and the chosen leg.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

private lemma interior_chart (h : DiskMap f W) (s : K ⊆ disk) :
    interior (f '' K) = f '' interior K := by
  have small : disk ∩ f ⁻¹' interior (f '' K) ⊆ K := by
    rw [inter_comm]
    calc
      _ ⊆ f ⁻¹' (f '' K) ∩ disk := inter_subset_inter_left _ (preimage_mono interior_subset)
      _ = K := h.bij.injOn.preimage_image_inter s
  have u := interior_maximal small
    (h.analytic.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior)
  refine Subset.antisymm ?_ (interior_maximal (image_mono interior_subset)
    (h.openImage _ isOpen_interior (interior_subset.trans s)))
  intro y t
  obtain ⟨z,p,rfl⟩ := interior_subset t
  exact ⟨z,u ⟨s p,t⟩,rfl⟩

private lemma chart_round (h : DiskMap φ V) (v : DiskMap g W)
    (p : A ⊆ disk) (d : Round (φ '' A)) : Round (g '' A) := by
  obtain ⟨χ,e⟩ := d
  have s : φ '' A ⊆ V := (h.bij.mapsTo.mono_left p).image_subset
  have b := (h.bij.injOn.mono p).bijOn_image.symm (h.bij.invOn_invFunOn.mono p s).symm
  have a := b.comp e.bij
  refine ⟨g ∘ invFunOn φ disk ∘ χ,DiskMap.of_bij ?_ ((v.bij.injOn.mono p).bijOn_image.comp a)⟩
  intro z i
  exact (v.analytic _ (p (a.mapsTo i))).comp
    ((h.inverse _ (s (e.bij.mapsTo i))).comp (e.analytic _ i))

/-- Initially every residue uses the same closed coordinate disk. -/
public lemma Tower.initial (h : Tower b m c ψ φ s G) (i : ℕ) :
    piece m c ψ φ s G i 0 = G i '' closedBall 0 (s^2) := by
  rw [piece,coords,layer,inter_comm,h.full.base.target.bij.injOn.preimage_image_inter h.slice.disk]

/-- The initial open piece has the stated radius in the leg chart. -/
public lemma Tower.initial_open (h : Tower b m c ψ φ s G) (p : i ≤ m) :
    interior (piece m c ψ φ s G i 0) = G i '' ball 0 (s^2) := by
  rw [h.initial,interior_chart (h.legs.chart i p) h.slice.disk,interior_closedBall']

/-- Every primary piece in a full tower has a disk as its interior. -/
public lemma Tower.round (h : Tower b m c ψ φ s G) (p : i ≤ m) (j : ℕ) :
    Round (interior (piece m c ψ φ s G i j)) := by
  have sub : coords m c ψ φ s j ⊆ disk := inter_subset_left
  have eq : φ '' coords m c ψ φ s j = layer m c ψ φ s j := by
    rw [coords,image_inter_preimage,
      inter_eq_self_of_subset_right ((h.full.weak j).layer_target h.slice j)]
  have r := (h.full.weak j).layer_round h.slice (j := j) le_rfl
  rw [← eq,interior_chart h.full.base.target sub] at r
  rw [piece,interior_chart (h.legs.chart i p) sub]
  exact chart_round h.full.base.target (h.legs.chart i p) (interior_subset.trans sub) r

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
