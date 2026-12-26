module

public import MandelbrotArea.AnnulusTurnCentered
public import MandelbrotArea.AnnulusTurnEstimate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# An initial weak width bound for every primary disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {m n k u : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes}
  {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {S T : Layout (Fin (m+1))}

/-- The initial period bound at every stage, with no chosen alignment
between charts or covering maps. The constant depends only on the weak
data and is uniform in the period and the selected slice. -/
public theorem AtStage.initial_width (a : AtStage S x ψ φ s G k u)
    (d : Windows.Block r b m n x ψ φ s G k) (p : 2 ≤ m)
    (l : u ≤ 8*(m+1)) (i : Fin (m+1)) :
    annularHeight (b.r^2) * S.width i ≤ 1 := by
  obtain ⟨T,t,e⟩ := leg_stage d p l
  have z := pow_pos b.inner 2
  have y := pow_lt_one₀ b.inner.le b.upper (by decide : 2 ≠ 0)
  refine (mul_le_mul_of_nonneg_left (a.same t i) (annular_pos z y).le).trans ?_
  apply T.annular i (d.legs.chart i.val (Nat.le_of_lt_succ i.isLt)) (e i) _ z y
  · rw [t.2]
    exact image_mono (d.frame.coords_small (by have := d.pos; omega))
  · rw [t.2,t.1]
    exact leg_isolated d i u

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
