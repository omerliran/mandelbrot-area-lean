module

public import MandelbrotArea.AnnulusTurnLeg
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
# Centering the layout at all physical leg origins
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

/-- One can also center the stage layout on all leg coordinates
simultaneously. -/
public theorem leg_stage (d : Windows.Block r b m n x ψ φ s G k) (p : 2 ≤ m)
    (l : u ≤ 8*(m+1)) :
    ∃ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k u ∧
      ∀ i, S.chart i 0 = G i.val 0 := by
  obtain ⟨D,o,z,-⟩ := d.hole_system l
  have charts (i : Fin (m+1)) : ClosedChart (D.chart i) (D.hole i) :=
    ⟨⟨_,D.extra i,D.analytic i,D.inj i⟩,rfl⟩
  have a (i : Fin (m+1)) : G i.val 0 ∈ interior (D.hole i) := by
    rw [z]
    exact leg_center d l i
  choose C y w using fun i => (charts i).recenter (a i)
  obtain ⟨B,f,g⟩ := charts_to_holes C D.hole y D.apart
  obtain ⟨S,_,s₀,h,-⟩ := B.layout (by rw [Fintype.card_fin]; omega)
  have j : B.exterior = D.exterior := by unfold Holes.exterior; rw [g]
  refine ⟨S,⟨s₀.trans (j.trans o),?_⟩,by rw [h,f]; exact w⟩
  intro i
  rw [← z,← g,Layout.island,h]
  rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
