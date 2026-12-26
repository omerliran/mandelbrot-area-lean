module

public import MandelbrotArea.StripEndBasic

/-!
# Compact images of closed substrips and horizontal levels
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {K : Set ℂ} {f : ℂ → ℂ} {s t p : ℝ} {z : ℂ}

public theorem StripEnd.periodic (d : StripEnd f K p) (i : z ∈ band 1) (n : ℤ) :
    f (z + (n:ℂ)*(p:ℂ)) = f z := by
  have h : Periodic (fun m : ℤ => f (z + (m:ℂ)*(p:ℂ))) 1 := by
    intro m
    simp only [Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc]
    exact d.step _ (band_translate i m _)
  simpa using h.int_mul_eq n

public theorem StripEnd.compact_band (d : StripEnd f K p) (h : 0 < s) (l : t < 1) :
    IsCompact (f '' {z | (z:ℂ).im ∈ Icc s t}) := by
  let D := Icc (0:ℝ) p ×ˢ Icc s t
  have c : IsCompact (xy '' D) :=
    (isCompact_Icc.prod isCompact_Icc).image (xy_eq.symm ▸ Complex.equivRealProdCLM.symm.continuous)
  have a : xy '' D ⊆ {z | (z:ℂ).im ∈ Icc s t} := by
    rintro _ ⟨u,j,rfl⟩
    change (xy u).im ∈ Icc s t
    rw [xy_im]
    exact j.2
  have b : {z | (z:ℂ).im ∈ Icc s t} ⊆ band 1 :=
    fun _ j => ⟨h.trans_le j.1,j.2.trans_lt l⟩
  have e : f '' {z | (z:ℂ).im ∈ Icc s t} = f '' (xy '' D) := by
    refine Subset.antisymm ?_ (image_mono a)
    rintro _ ⟨w,j,rfl⟩
    obtain ⟨n,x,q,r⟩ := reduce_point d.pos w
    exact ⟨_,⟨(x,w.im),⟨q,j⟩,r.symm⟩,d.periodic (b j) n⟩
  rw [e]
  exact c.image_of_continuousOn (d.reg.continuousOn.mono (a.trans b))

public theorem StripEnd.compact_level (d : StripEnd f K p) (h : 0 < t) (l : t < 1) :
    IsCompact (stripLevel f t) := by
  have e : stripLevel f t = f '' {z | (z:ℂ).im ∈ Icc t t} := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      exact ⟨hline t u,by simp,rfl⟩
    · rintro _ ⟨w,j,rfl⟩
      refine ⟨w.re,congrArg f ?_⟩
      exact Complex.ext (hline_re _ _) ((hline_im _ _).trans (le_antisymm j.1 j.2))
  rw [e]
  exact d.compact_band h l

public theorem StripEnd.connected_level (d : StripEnd f K p) (h : 0 < t) (l : t < 1) :
    IsConnected (stripLevel f t) :=
  isConnected_range (d.reg.continuousOn.comp_continuous (hline_cont t)
    (fun u => hline_in ⟨h,l⟩ u))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
