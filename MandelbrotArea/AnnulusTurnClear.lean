module

public import MandelbrotArea.AnnulusTurnRing

/-!
# Clearing the closed disk while fixing the two boundary loops
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K U V L : Set ℂ} {C : ℂ → ℂ}

public theorem ClosedChart.clear (a : ClosedChart C K)
    (o : IsOpen V) (m : K ⊆ V) (k : IsCompact L) (d : Disjoint K L)
    (u : IsCompact U) (n : C 0 ∉ U) :
    ∃ F : ℂ → ℂ, Continuous F ∧ EqOn F id L ∧ MapsTo F V V ∧
      ∀ z ∈ U, F z ∉ K := by
  have sub : K ⊆ V ∩ Lᶜ := fun _ hz => ⟨m hz, disjoint_left.mp d hz⟩
  obtain ⟨r, large, reg, inj, into⟩ := a.grow (o.inter k.isClosed.isOpen_compl) sub
  have pos := zero_lt_one.trans large
  obtain ⟨ψ, b, center⟩ := round_chart (c := 0) pos (by simpa using pos)
  have chart : DiskMap (C ∘ ψ) (C '' ball 0 r) :=
    DiskMap.of_bij (reg.comp b.analytic b.bij.mapsTo) (inj.bijOn_image.comp b.bij)
  have inside : K ⊆ C '' ball 0 r := by
    rw [← a.image]
    exact image_mono (closedBall_subset_ball large)
  have avoid : (C ∘ ψ) 0 ∉ U := by rwa [comp_apply, center]
  obtain ⟨F, cont, _, gone, keep⟩ := Windows.clear_disk chart a.compact inside u avoid
  obtain ⟨stay, _, _, fixed⟩ := keep 1
  refine ⟨fun z => F (1,z), cont.comp (continuous_const.prodMk continuous_id), ?_, ?_, gone⟩
  · intro z hz
    exact fixed z (fun h => (into.image_subset h).2 hz)
  intro z hz
  by_cases h : z ∈ C '' ball 0 r
  · exact (into.image_subset (stay z h)).1
  change F (1,z) ∈ V
  rwa [fixed z h]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
