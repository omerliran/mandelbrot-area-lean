module

public import MandelbrotArea.SolidRoots
public import MandelbrotArea.CircleCuts
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith

/-!
# Square roots of continuous data on compact sets equal to their hulls

Two real separating functions give a continuous plane map with only
finitely many zeros. The quotient with the prescribed data avoids the
negative real axis on the compact set.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section

variable {K U : Set ℂ} {f : ℂ → ℂ} {u v : ℂ → ℝ}

private lemma cone_coordinate (k : IsCompact K) (hu : ContinuousOn u K)
    (hv : ContinuousOn v K) (h : ∀ x ∈ K, u x = 0 → v x ≠ 0) (t : Julia.Thin U) :
    ∃ g : ℂ → ℝ, Continuous g ∧ Julia.Thin {x | g x = 0} ∧
      ({x | g x = 0} ∩ U).Finite ∧
      ∀ x ∈ K, |v x| ≤ |u x| → g x ≠ 0 ∧ ∀ p : ℝ, p ≤ 0 → u x ≠ p * g x := by
  let P := {x ∈ K | |v x| ≤ u x}
  let N := {x ∈ K | |v x| ≤ -u x}
  have kp : IsCompact P :=
    k.of_isClosed_subset (k.isClosed.isClosed_le hv.abs hu) (fun _ e ↦ e.1)
  have kn : IsClosed N := k.isClosed.isClosed_le hv.abs hu.neg
  have dj : Disjoint P N := by
    apply disjoint_left.mpr
    rintro x ⟨i,l⟩ ⟨_,m⟩
    have a := abs_nonneg (v x)
    exact h x i (by linarith) (abs_eq_zero.mp (by linarith))
  obtain ⟨g,c,l,r,b,a⟩ := Julia.cones kp kn dj t
  refine ⟨g,c,b,a,fun x i y ↦ ?_⟩
  have w : u x ≠ 0 := by
    intro e
    rw [e,abs_zero] at y
    exact h x i e (abs_eq_zero.mp (le_antisymm y (abs_nonneg _)))
  rcases lt_or_gt_of_ne w with m|m
  · rw [abs_of_neg m] at y
    have z := r x ⟨i,y⟩
    exact ⟨z.ne,fun _ n ↦ ne_of_lt (m.trans_le (mul_nonneg_of_nonpos_of_nonpos n z.le))⟩
  rw [abs_of_pos m] at y
  have z := l x ⟨i,y⟩
  exact ⟨z.ne',fun _ n ↦ ne_of_gt ((mul_nonpos_of_nonpos_of_nonneg n z.le).trans_lt m)⟩

/-- A nonvanishing continuous function on a compact set equal to its
entire-function hull admits a continuous square root there. -/
public theorem solid_root (k : IsCompact K) (s : Envelope.solid K ⊆ K)
    (c : ContinuousOn f K) (h : ∀ x ∈ K, f x ≠ 0) :
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ x ∈ K, g x ^ 2 = f x := by
  have a := Complex.continuous_re.comp_continuousOn c
  have b := Complex.continuous_im.comp_continuousOn c
  obtain ⟨g,d,t,_,l⟩ := cone_coordinate k a b
    (fun x i e j ↦ h x i (Complex.ext e j)) Julia.empty_thin
  obtain ⟨r,e,_,w,m⟩ := cone_coordinate k b a
    (fun x i j y ↦ h x i (Complex.ext y j)) t
  let G (x : ℂ) : ℂ := ⟨g x,r x⟩
  have cg : Continuous G := by
    simp only [G,Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp d).add
      ((Complex.continuous_ofReal.comp e).mul continuous_const)
  have fg : {x | G x = 0}.Finite :=
    w.subset fun _ z ↦ ⟨congrArg Complex.im z,congrArg Complex.re z⟩
  have cut (x : ℂ) (i : x ∈ K) (p : ℝ) (n : p ≤ 0) : f x ≠ p * G x := by
    intro z
    rcases le_total |(f x).im| |(f x).re| with y|y
    · apply (l x i y).2 p n
      change (f x).re = p * g x
      rw [z,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    apply (m x i y).2 p n
    change (f x).im = p * r x
    rw [z,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have gn (x : ℂ) (i : x ∈ K) : G x ≠ 0 := by
    intro z
    rcases le_total |(f x).im| |(f x).re| with y|y
    · exact (l x i y).1 (congrArg Complex.re z)
    exact (m x i y).1 (congrArg Complex.im z)
  obtain ⟨R,dR,q⟩ := Envelope.root k s cg fg gn
  have sl (x : ℂ) (i : x ∈ K) : f x / G x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra! j
    apply cut x i _ j.1
    rw [← div_eq_iff (gn x i)]
    exact Complex.ext rfl j.2
  refine ⟨fun x ↦ Complex.sqrt (f x / G x) * R x,
    (Complex.continuousOn_sqrt.comp (c.div cg.continuousOn gn) (fun _ i ↦ sl _ i)).mul
      dR.continuousOn,fun x i ↦ ?_⟩
  rw [mul_pow,q x i,Complex.sqrt,Complex.cpow_ofNat_inv_pow,div_mul_cancel₀ _ (gn x i)]

end
end MandelbrotArea.Periods.Renorm.Coverage
