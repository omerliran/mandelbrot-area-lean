module

public import MandelbrotArea.StringDisjoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Square summability over the retained pieces of an inverse orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm MandelbrotArea.Rigidity MandelbrotArea.Rigidity.Backward
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Moving
noncomputable section


variable {a c w z : ℂ} {n i j k : ℕ} {r R t A B K : ℝ}
  {G : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {p : ℂ → ℂ}
  {I J : Finset ℕ}

variable {u : ℕ → ℝ}

public lemma Separated.squares (d : Separated I G)
    (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A) (p : ∀ i ∈ I, 0 < u i)
    (r : ∀ i ∈ I, u i ≤ 1/16)
    (e : ∀ i ∈ I, ∀ j ∈ I, i < j →
      Disjoint (G i '' ball 0 (u i)) (G j '' ball 0 (u j))) :
    ∑ i ∈ I, (u i * scale G i)^2 ≤ (5*A)^2 := by
  have f (i) (l : i ∈ I) :
      ball (G i 0) (u i * scale G i/4) ⊆ G i '' ball 0 (u i) := by
    have m : ball (0:ℂ) (u i) ⊆ disk := ball_subset_ball (by linarith [r i l])
    exact koebe_quarter' ((d.hol i l).mono m) ((d.inj i l).mono m)
  have k := radii_area (I:=I) (X:=fun i ↦ G i 0) (u:=fun i ↦ u i * scale G i/4)
    (show 0 ≤ 5*A/4 by positivity)
    (fun i l ↦ by have := p i l; unfold scale; positivity)
    (fun i l ↦ by
      have v := mul_le_mul_of_nonneg_right (r _ l) (show 0 ≤ scale G i from norm_nonneg _)
      linarith [d.bound l, b _ l])
    (fun i l j m v ↦ (e i l j m v).mono (f i l) (f j m))
  simp only [div_pow,← Finset.sum_div] at k
  linarith

namespace StringOfDisks

variable (h : StringOfDisks c n G)
include h

public lemma inv_disjoint (p : Fractions n I G u) (l : i ∈ I) (m : j ∈ I) (b : i < j) :
    Disjoint ((G i)⁻¹ '' ball 0 (u i)) ((G j)⁻¹ '' ball 0 (u j)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,v,rfl⟩ ⟨y,w,e⟩
  exact Set.disjoint_left.mp (h.disjoint p l m b) ⟨x,v,rfl⟩ ⟨y,w,inv_injective e⟩

public lemma sum_sq (p : Fractions n I G u) (a : 0 < A) (b : ∀ i ∈ I, ‖G i 0‖ ≤ A) :
    ∑ i ∈ I, (u i * scale G i)^2 ≤ (5*A)^2 :=
  (h.separated p.earlier).squares a b p.pos p.small (fun _ v _ w ↦ h.disjoint p v w)

public lemma inv_sum_sq (p : Fractions n I G u) (a : 0 < A) (b : ∀ i ∈ I, A ≤ ‖G i 0‖) :
    ∑ i ∈ I, (u i * (scale G i / ‖G i 0‖^2))^2 ≤ (5*A⁻¹)^2 := by
  have d := h.separated p.earlier
  refine le_trans ?_ (d.invert.squares (inv_pos.mpr a) ?_ p.pos p.small
    (fun _ v _ w ↦ h.inv_disjoint p v w))
  · exact Finset.sum_le_sum (fun i l ↦ by rw [d.inv_scale l])
  · intro i l
    rw [Pi.inv_apply,norm_inv]
    exact (inv_le_inv₀ (a.trans_le (b i l)) a).mpr (b _ l)

end StringOfDisks

end
end MandelbrotArea.Rigidity.Moving
