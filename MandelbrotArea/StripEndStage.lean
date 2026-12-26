module

public import MandelbrotArea.StripEndClear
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
# Putting all original disks inside their later strip neighborhoods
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
variable {a ε : ℝ} {N : ℕ}

/-- A prescribed accuracy places each original closed disk inside
the small lower collar of every corresponding later stage. -/
public theorem AtStage.contained (t : AtStage T x ψ φ s G k u)
    (d : Windows.Block r b m n x ψ φ s G k) (p : 2 ≤ m) (l : u ≤ 8*(m+1))
    (h : 0 < a) (c : a ≤ 1/2) (g : 4*a ≤ annularHeight (b.r^2))
    (e : 3 ≤ N*a) (w : r ≤ clearance N) (i : Fin (m+1)) :
    Windows.piece m x ψ φ s G i.val k ⊆ T.pool i (a*T.width i) := by
  have j := t.initial_width d p l i
  have v : 4*(a*T.width i) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right g (T.width_pos i).le).trans j
  have z := Nat.le_of_lt_succ i.isLt
  have y := d.near _ z (k + turns m i.val u) (Nat.le_add_right _ _)
    (Nat.add_le_add_left (turns_bound z l) _)
  rw [← show T.island i = Windows.piece m x ψ φ s G i.val (k + turns m i.val u) from t.2 i] at y
  intro x u₀
  obtain ⟨b₀,b₁,b₂⟩ := y x u₀
  exact (T.stripEnd i).clearance_at h c v e b₁ (mem_ball.mpr
    (b₂.trans_le (mul_le_mul_of_nonneg_right w diam_nonneg)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
