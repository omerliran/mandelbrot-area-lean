module

public import MandelbrotArea.DyadicLens
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nesting of little filled Julia sets along the dyadic tower

The two consecutive half-period images of the next source are in
the current source. On the common part of the two little Julia sets
the right-hand inverse is forced.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

@[expose] public def orient (j : ℕ) (z : ℂ) := (-1:ℂ)^(j+1)*z
@[expose] public def halfReturn (t : ℝ) (j : ℕ) := (quad (-(t:ℂ)))^[2^j]

@[simp] public lemma orient_twice (j : ℕ) (z : ℂ) : orient j (orient j z) = z := by
  rw [orient,orient,← mul_assoc,← sq,pow_sign,one_mul]

@[simp] public lemma orient_sq (j : ℕ) (z : ℂ) : (orient j z)^2 = z^2 := by
  rw [orient,mul_pow,pow_sign,one_mul]

@[simp] public lemma orient_norm (j : ℕ) (z : ℂ) : ‖orient j z‖ = ‖z‖ := by
  simp [orient]

public lemma half_twice (t : ℝ) (j : ℕ) (z : ℂ) :
    halfReturn t j (halfReturn t j z) = halfReturn t (j+1) z := by
  rw [halfReturn,halfReturn,pow_succ,mul_two,iterate_add_apply]

namespace Itinerary

@[expose] public def overlap (t : ℝ) (j : ℕ) :=
  little t (j+1) ∩ halfReturn t j '' little t (j+1)

variable {t : ℝ} {j : ℕ} {w z : ℂ}

public lemma from_back (h : w ∈ ball 0 (targetRadius t j)) (e : z^2 = back t j w) :
    z ∈ source t j :=
  ⟨orient j w,mem_ball_zero_iff.mpr (by rw [orient_norm]; exact mem_ball_zero_iff.mp h),by
    change back t j (orient j (orient j w)) = z^2
    rw [orient_twice,e]⟩

public lemma little_source : little t j ⊆ source t j := fun _ hz ↦ hz 0

public lemma little_maps (t : ℝ) (j : ℕ) :
    MapsTo (halfReturn t j) (little t j) (little t j) := by
  intro z hz n
  exact hz (n+1)

public lemma overlap_maps (t : ℝ) (j : ℕ) :
    MapsTo (halfReturn t j) (overlap t j) (overlap t j) := by
  rintro _ ⟨h,⟨z,hz,rfl⟩⟩
  exact ⟨by rw [half_twice]; exact little_maps t _ hz,_,h,rfl⟩

variable (v : Itinerary t)
include v

public lemma source_disk (j : ℕ) : source t j ⊆ ball 0 (targetRadius t j) :=
  subset_closure.trans (v.restriction j).inside

public lemma short (j : ℕ) : targetRadius t (j+1) < targetRadius t j := by
  rw [targetRadius]
  linarith [v.room j,(v j).1]

public lemma backed (h : w ∈ ball 0 (targetRadius t j)) (e : z^2 = back t j w) :
    orient j (halfReturn t j z) = w := by
  obtain ⟨L,T,d⟩ := v.range j
  have u := d.route.inverse (left_mem_Icc.mpr d.total.le) (right_mem_Icc.mpr d.total.le) d.total
  rw [d.at_right,d.at_left,round_center] at u
  change orient _ ((quad _)^[2^j] _) = _
  rw [poly_value,e,(u w h).2.1]
  exact orient_twice _ _

public lemma raw (hz : z ∈ source t j) :
    z^2 = back t j (orient j (halfReturn t j z)) := by
  obtain ⟨y,hy,e⟩ := hz
  have h : orient j y ∈ ball 0 (targetRadius t j) :=
    mem_ball_zero_iff.mpr (by rw [orient_norm]; exact mem_ball_zero_iff.mp hy)
  rw [v.backed h e.symm]
  exact e.symm

public lemma next {a b B : ℝ} (d : Enclosure t j a b B) (hz : z ∈ source t (j+1)) :
    z ∈ source t j ∧ halfReturn t j z ∈ source t j ∧
    orient j (halfReturn t j z) ∈ round a b := by
  obtain ⟨y,hy,e⟩ := hz
  let w := -orient (j+1) y
  have h : w ∈ ball 0 (targetRadius t (j+1)) :=
    mem_ball_zero_iff.mpr (by rw [show w = -orient _ _ from rfl,norm_neg,orient_norm]
                              exact mem_ball_zero_iff.mp hy)
  have k : z^2 = back t j (inverseStep t j w) := by
    change rev _ _ _ = z^2 at e
    rw [← e,rev,back]
    rfl
  obtain ⟨s,i,_⟩ := d.branch w h
  have u := d.outer_disk s
  have m := v.backed u k
  refine ⟨from_back u k,from_back (ball_subset_ball (v.short j).le h) ?_,m.symm ▸ s⟩
  rw [← orient_sq j,m,i]

public lemma nest_source (j : ℕ) : source t (j+1) ⊆ source t j := by
  obtain ⟨a,b,B,d⟩ := v.enclosure j
  exact fun _ hz ↦ (v.next d hz).1

public theorem nest_little (j : ℕ) : little t (j+1) ⊆ little t j := by
  obtain ⟨a,b,B,d⟩ := v.enclosure j
  intro z hz
  have h (n : ℕ) : (halfReturn t j)^[n] z ∈ little t (j+1) ∨
      (halfReturn t j)^[n] z ∈ halfReturn t j '' little t (j+1) := by
    induction n with
    | zero => exact Or.inl hz
    | succ n ih =>
      rw [iterate_succ_apply']
      rcases ih with a|⟨x,hx,p⟩
      · exact Or.inr ⟨_,a,rfl⟩
      · rw [← p,half_twice]
        exact Or.inl (little_maps _ _ hx)
  intro n
  rcases h n with u|⟨x,hx,e⟩
  · exact v.nest_source j (little_source u)
  · change (halfReturn t j)^[n] z ∈ _
    rw [← e]
    exact (v.next d (little_source hx)).2.1

public theorem overlap_unique (j : ℕ) : (overlap t j).Subsingleton := by
  obtain ⟨a,b,B,d⟩ := v.enclosure j
  obtain ⟨K,i⟩ := d.inside
  have right {z} (h : z ∈ overlap t j) : orient j z ∈ round a b := by
    obtain ⟨_,⟨x,hx,rfl⟩⟩ := h
    exact (v.next d (little_source hx)).2.2
  have l : orient j '' overlap t j ⊆ Enclosure.lens t j B := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_ball_zero_iff.mpr (by
      rw [orient_norm]
      exact mem_ball_zero_iff.mp (v.source_disk _ (little_source hx.1))),d.larger (right hx)⟩
  have s : SurjOn (inverseStep t j) (orient j '' overlap t j) (orient j '' overlap t j) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,⟨_,overlap_maps t j hx,rfl⟩,?_⟩
    rw [inverseStep,comp_apply,← v.raw (v.nest_source j (little_source hx.1)),← orient_sq j]
    exact right_square (d.pos.trans (round_re (right hx)).1)
  intro x hx y hy
  have u := i.subsingleton l s (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  simpa only [orient_twice] using congrArg (orient j) u

end Itinerary

end
end MandelbrotArea.Periods.Doubling
