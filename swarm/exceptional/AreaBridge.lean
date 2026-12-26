import FiniteTransfer
import OrbitWitness.B00

/-!
# Identifying the two public contexts

The orbit, return and radial definitions are checked separately. Only
the types of the records for disk maps and quadratic-like restrictions
differ between the two copies of the journal's declarations.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace ScienceJournal
open ScienceJournal.MandelbrotArea ScienceJournal.MandelbrotArea.Periods

private theorem return_from_boundary {c : ℂ} {n : ℕ}
    (h : OrbitWitness.MandelbrotArea.Periods.Renorm.HasReturn c n) : Renorm.HasReturn c n := by
  obtain ⟨U,V,H,h0⟩ := h
  refine ⟨U,V,⟨H.open_source,H.open_target,H.relatively_compact,H.inside,
    H.analytic,H.maps,H.proper,?_⟩,h0⟩
  obtain ⟨φ,ψ,f,g,e,s⟩ := H.degree_two
  exact ⟨φ,ψ,⟨f.analytic,f.bij,f.openImage⟩,⟨g.analytic,g.bij,g.openImage⟩,e,s⟩

theorem from_boundary (h :
    MeasureTheory.volume {c : ℂ | c ∈ frontier OrbitWitness.MandelbrotArea.M ∧
  OrbitWitness.MandelbrotArea.Periods.NoRenormalization c ∧ OrbitWitness.MandelbrotArea.Periods.CriticalRecurrent c ∧
  ¬ OrbitWitness.MandelbrotArea.Periods.Indifferent c} = 0) : Branches := by
  refine assemble (measure_mono_null ?_ h) finite_transfer
  rintro c ⟨hf,hn,hr,hi⟩
  exact ⟨hf,fun n hq hx => hn n hq (return_from_boundary hx),hr,hi⟩

namespace MandelbrotArea.Periods
open Filter MeasureTheory
open scoped Topology

def layer (q : ℕ) := test q \ ⋃ i : ℕ, ⋃ _ : i < q, test i

noncomputable def area (q : ℕ) := volume.real (layer q)

noncomputable def piece (q : ℕ) (z : ℂ) := (area q : ℂ) * (2*z^q/(1+z^q))

noncomputable def B (z : ℂ) := ∑' q, piece q z

noncomputable def scaledRadial (w : ℂ) :=
  limUnder (𝓝[<] (1:ℝ)) (fun r ↦ ((1-r:ℝ):ℂ) * B (r*w))

def RadialConvergence : Prop :=
  (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun q ↦ piece q z) (B z)) ∧
  (∀ w : ℂ, ‖w‖ = 1 → Tendsto (fun r : ℝ ↦ ((1-r:ℝ):ℂ) * B (r*w))
    (𝓝[<] (1:ℝ)) (𝓝 (scaledRadial w)))

end MandelbrotArea.Periods

namespace MandelbrotArea.Periods

theorem layer_eq (q : ℕ) : layer q = _root_.MandelbrotArea.Periods.layer q := by
  have t (k : ℕ) : test k = _root_.MandelbrotArea.Periods.test k := by
    unfold test _root_.MandelbrotArea.Periods.test
    simp only [orbit_eq]
  unfold layer _root_.MandelbrotArea.Periods.layer
  simp only [t]

theorem piece_eq (q : ℕ) (z : ℂ) : piece q z = _root_.MandelbrotArea.Periods.piece q z := by
  unfold piece area
  rw [layer_eq]
  rfl

theorem B_eq : B = _root_.MandelbrotArea.Periods.B := by
  funext z
  exact tsum_congr fun q => piece_eq q z

theorem radial_eq (z : ℂ) : scaledRadial z = _root_.MandelbrotArea.Periods.scaledRadial z := by
  unfold scaledRadial
  rw [B_eq]
  rfl

theorem convergence : RadialConvergence := by
  constructor
  · intro z hz
    suffices Summable (fun q => piece q z) from this.hasSum
    apply Summable.of_norm_bounded
      (_root_.MandelbrotArea.Periods.area_sum.mul_right (2/(1-‖z‖)))
    intro q
    rw [piece_eq]
    exact _root_.MandelbrotArea.Periods.piece_bound le_rfl hz q
  intro w hw
  rw [B_eq,radial_eq,_root_.MandelbrotArea.Periods.scaledRadial_eq hw]
  exact _root_.MandelbrotArea.Periods.radial_limit hw

end MandelbrotArea.Periods

theorem Branches.radial (b : Branches) :
    RadialConvergence ∧ HasSum (fun w : {z : ℂ | ‖z‖ = 1} ↦ scaledRadial w.val)
      (-2 * (volume.real M : ℂ)) := by
  refine ⟨convergence,?_⟩
  simp only [radial_eq]
  exact b.radial_sum

end ScienceJournal
