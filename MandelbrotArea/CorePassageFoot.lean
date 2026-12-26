module

public import MandelbrotArea.CorePassageMove

/-!
# Deck transformations carry the opposite foot
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {Idx : Type} {S : Layout Idx} {g : ℂ → ℂ} {z : ℂ}

public theorem Side.foot_move (X : Side S) (d : ClosedDeck S.proj g) (m : z ∈ disk) :
    (X.move d).foot (g z) = g (X.foot z) := by
  have e := X.orient.toEnds
  obtain ⟨t,p,h⟩ := d.positive_factor e
  have l : 0 ≤ (-(‖X.coord z‖:ℂ)).im := by simp
  have u : ‖X.foot z‖ = 1 := by
    simpa only [foot, Complex.ofReal_neg] using e.source_unit (-‖X.coord z‖)
  have i := mem_closedBall_zero_iff.mpr u.le
  have n : X.foot z ≠ X.right := e.source_avoids l
  have v : g (X.foot z) ≠ g X.right :=
    fun a => n (d.closed.injOn i (mem_closedBall_zero_iff.mpr e.right.le) a)
  have b : target X.left X.right (X.foot z) = -(‖X.coord z‖:ℂ) := e.back l
  have q : target (g X.left) (g X.right) (g (X.foot z)) =
      -(‖target (g X.left) (g X.right) (g z)‖:ℂ) := by
    rw [h _ i n, b, h _ (ball_subset_closedBall m) (e.ne_right m), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos p, Complex.ofReal_mul, mul_neg]
    rfl
  exact (congrArg (source (g X.left) (g X.right)) q.symm).trans ((d.carry e).undo v)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
