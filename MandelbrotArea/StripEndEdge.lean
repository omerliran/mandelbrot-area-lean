module

public import MandelbrotArea.StripEndBasic

/-!
# The edge and the open image of a low band
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ} {p t : ℝ}

public theorem StripEnd.level_out (d : StripEnd f K p) (h : 0 < t) (l : t < 1/2) :
    Disjoint (filledStrip f K t) (stripLevel f t) := by
  apply disjoint_left.mpr
  rintro _ m ⟨u,rfl⟩
  have a : hline t u ∈ band (1/2) := hline_in ⟨h,l⟩ u
  rcases m with k | ⟨z,b,e⟩
  · exact d.misses _ (band_thin (half_lt_self one_pos).le a) k
  obtain ⟨n,q⟩ := (d.fibers (band_thin l.le b) a).mp e
  exact b.2.ne (by rw [q]; simp)

public theorem StripEnd.level_in (d : StripEnd f K p) (h : 0 < t) (l : t < 1) :
    stripLevel f t ⊆ closure (f '' band t) := by
  rintro _ ⟨u,rfl⟩
  have a : hline t u ∈ band 1 := hline_in ⟨h,l⟩ u
  apply mem_closure_image (d.reg _ a).continuousAt
  have c : Continuous (fun s => hline s u) := by unfold hline; fun_prop
  have m : MapsTo (fun s => hline s u) (Ioo 0 t) (band t) := fun _ b => hline_in b u
  exact closure_mono m.image_subset
    (mem_closure_image c.continuousAt (by rw [closure_Ioo h.ne]; exact right_mem_Icc.mpr h.le))

public theorem StripEnd.image_open (d : StripEnd f K p) (l : t ≤ 1) :
    IsOpen (f '' band t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,m,rfl⟩
  have a := band_thin l m
  rw [← (d.reg _ a).hasStrictDerivAt.map_nhds_eq (d.nz _ a)]
  exact image_mem_map ((band_open _).mem_nhds m)

end MandelbrotArea.Periods.Renorm.Coverage.Surface
