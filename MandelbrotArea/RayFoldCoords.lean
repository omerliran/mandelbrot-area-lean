module

public import MandelbrotArea.RayFoldBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinates on the tapered strip

The first row collapses to the origin. At positive longitudinal
coordinates the open rows describe exactly the strict width inequality.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {L : ℝ} {O : Set ℂ} {C₀ : ℝ × ℝ → ℂ} {w : ℝ → ℝ}

public theorem Taper.bound (h : Taper C₀ L O w) (z : Row L) :
    |(rowPos w z).2| ≤ w z.1.val := by
  have p : 0 ≤ w z.1.val := by
    rcases z.1.property.1.eq_or_lt with e|d
    · rw [← e,h.zero]
    exact (h.pos _ ⟨d,z.1.property.2⟩).le
  change |(2*z.2.val-1) * w z.1.val| ≤ w z.1.val
  rw [abs_mul,abs_of_nonneg p]
  exact mul_le_of_le_one_left p (abs_le.mpr ⟨by linarith only [z.2.property.1],
    by linarith only [z.2.property.2]⟩)

public theorem Taper.inside_band (h : Taper C₀ L O w) (z : Row L)
    (p : 0 < z.1.val) : rowPos w z ∈ band L := by
  have a : z.1.val ∈ Ioo 0 L := ⟨p,z.1.property.2⟩
  exact ⟨a,abs_lt.mp (((h.bound z).trans (h.small _ a)).trans_lt a.2)⟩

public theorem Taper.coords_into (h : Taper C₀ L O w) :
    MapsTo (rowPos w) (univ : Set (Row L)) (insert (0,0) (band L)) := by
  intro z _
  rcases z.1.property.1.eq_or_lt with e|p
  · exact Or.inl (by simp [rowPos,e.symm,h.zero])
  exact Or.inr (h.inside_band z p)

public theorem Taper.coord_cont (h : Taper C₀ L O w) :
    Continuous (rowPos (L := L) w) := by
  have c := h.co
  unfold rowPos
  fun_prop

public theorem Taper.coord_open (h : Taper C₀ L O w) :
    IsOpen (rowPos w '' openRows L) := by
  have eq : rowPos w '' openRows L =
      Prod.fst ⁻¹' Ioo 0 L ∩ {z : ℝ × ℝ | |z.2| < w z.1} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,t⟩,⟨p,a,b⟩,rfl⟩
      have lo : 0 < t.val := lt_of_le_of_ne t.property.1 (fun e ↦ a (Subtype.ext e.symm))
      have hi : t.val < 1 := lt_of_le_of_ne t.property.2 (fun e ↦ b (Subtype.ext e))
      have u : x.val ∈ Ioo 0 L := ⟨p,x.property.2⟩
      have d := h.pos _ u
      refine ⟨u,?_⟩
      change |(2*t.val-1) * w x.val| < w x.val
      rw [abs_mul,abs_of_pos d]
      exact mul_lt_of_lt_one_left d (abs_lt.mpr ⟨by linarith only [lo],by linarith only [hi]⟩)
    rintro ⟨x,y⟩ ⟨a,b⟩
    change x ∈ Ioo 0 L at a
    change |y| < w x at b
    have d := h.pos x a
    have near : |y / w x| < 1 := by rwa [abs_div,abs_of_pos d,div_lt_one d]
    let t := (y / w x + 1) / 2
    have lo : 0 < t := by unfold t; linarith only [(abs_lt.mp near).1]
    have hi : t < 1 := by unfold t; linarith only [(abs_lt.mp near).2]
    refine ⟨(⟨x,a.1.le,a.2⟩,⟨t,lo.le,hi.le⟩),⟨a.1,?_,?_⟩,?_⟩
    · exact fun e ↦ lo.ne' (congrArg Subtype.val e)
    · exact fun e ↦ hi.ne (congrArg Subtype.val e)
    refine Prod.ext rfl ?_
    change (2*t-1) * w x = y
    rw [show 2*t-1 = y / w x by unfold t; ring,div_mul_cancel₀ _ d.ne']
  rw [eq]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.abs (h.co.comp continuous_fst))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
