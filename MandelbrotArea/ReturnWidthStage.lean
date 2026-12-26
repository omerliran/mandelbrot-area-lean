module

public import MandelbrotArea.ReturnWidthBasic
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
# Layouts of the primary disks at each stage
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

/-- The layout has the actual primary disks of the indicated stage. -/
@[expose] public def AtStage (S : Layout (Fin (m+1))) (x : ℂ) (ψ φ : ℂ → ℂ)
    (s : ℝ) (G : ℕ → ℂ → ℂ) (k u : ℕ) : Prop :=
  S.region = (holes m x ψ φ s G k u)ᶜ ∧
  ∀ i, S.island i = hole m x ψ φ s G k u i.val

public theorem stage_exists (d : Windows.Block r b m n x ψ φ s G k) (p : 2 ≤ m)
    (l : u ≤ 8*(m+1)) :
    ∃ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k u ∧
      ∀ i, S.chart i 0 = (quad x)^[i.val] 0 := by
  obtain ⟨S,a,e,h,-⟩ := d.rectangles p l
  exact ⟨S,⟨a,e⟩,h⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
