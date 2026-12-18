module

public import MandelbrotArea.RimReturnStripDisjoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Pullback of a neighborhood excluding entire competing intervals
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

namespace Strip
variable {A B L R x y : ℝ}

/-- This neighborhood can intersect competitors, while excluding
containment of any one of them. -/
public structure Window (t : ℝ) (q : ℕ) (z : ℂ) (i : ℕ) (A B : ℝ) : Prop where
  low : A < left t z i
  high : right t z i < B
  alone : ∀ j, 0 < j → j ≤ q → j ≠ i → ¬ band t z j ⊆ Ioo A B

public lemma Window.inside (h : Window t q z i A B) : band t z i ⊆ Ioo A B :=
  (Icc_subset_Ioo_iff (ordered _ _ _)).mpr ⟨h.low,h.high⟩

variable (r : Strip t q z) (p : 0 < i) (l : i < q) (h : Window t q z (i+1) A B)
include r p l h

public lemma Window.clears : t ≤ A := by
  by_contra! e
  apply h.alone 1 (by decide) r.track.pos (by omega)
  rw [band,Icc_subset_Ioo_iff (ordered _ _ _),r.start_left.1]
  exact ⟨e,(r.first_earlier (by omega) l).trans ((ordered t z _).trans_lt h.high)⟩

omit p l in
private lemma valid (g : RealBounds.Lifts t L R A B) (a : L < left t z i)
    (b : right t z i < R) : Window t q z i L R := by
  refine ⟨a,b,fun j u v e m ↦ ?_⟩
  rcases v.eq_or_lt with f|f
  · subst j
    have w := (endpoints t z q).2
    rw [r.ends] at w
    rcases g with k|k
    · exact k.1.not_gt (m w).1
    · exact k.1.not_gt (m w).2
  · apply h.alone (j+1) (by omega) f (by omega)
    exact (r.onto u f).trans (image_subset_iff.mpr fun _ hx ↦ g.maps (m hx))

public lemma Window.pull : ∃ L R, Window t q z i L R ∧ RealBounds.Lifts t L R A B := by
  have a := h.clears r p l
  let x := Real.sqrt (A-t)
  let y := Real.sqrt (B-t)
  have px : 0 ≤ x := Real.sqrt_nonneg _
  have py : 0 ≤ y := Real.sqrt_nonneg _
  have ex : A = realMap t x := by rw [realMap,show x^2=A-t from
    Real.sq_sqrt (by linarith),sub_add_cancel]
  have ey : B = realMap t y := by
    have k := h.inside (endpoints t z (i+1)).1
    rw [realMap,show y^2=B-t from Real.sq_sqrt (by linarith [k.1,k.2]),sub_add_cancel]
  have g : MapsTo (realMap t) (band t z i) (Ioo A B) := fun _ u ↦ h.inside (r.maps p l u)
  have m := g (show left t z i ∈ band t z i from ⟨le_rfl,ordered _ _ _⟩)
  have n := g (show right t z i ∈ band t z i from ⟨ordered _ _ _,le_rfl⟩)
  rw [mem_Ioo,ex,ey] at m n
  simp only [realMap] at m n
  rcases r.signs p l with d|d
  · have k : RealBounds.Lifts t x y A B := Or.inl ⟨px,ex,ey⟩
    exact ⟨x,y,valid r h k (by nlinarith [m.1]) (by nlinarith [n.2]),k⟩
  · have k : RealBounds.Lifts t (-y) (-x) A B := Or.inr ⟨neg_nonpos.mpr px,
      by simpa only [realMap,neg_sq] using ex,by simpa only [realMap,neg_sq] using ey⟩
    exact ⟨-y,-x,valid r h k (by nlinarith [m.2]) (by nlinarith [n.1]),k⟩

end Strip

end Inverse

end
end MandelbrotArea.Rigidity.Segment
