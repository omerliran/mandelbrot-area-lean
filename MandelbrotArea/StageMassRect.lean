module

public import MandelbrotArea.StageMassSum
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
# Disjoint physical rectangles with relative mass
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
variable {ε a : ℝ} {i j : Fin (m+1)}
/-- A finite block supplies the rectangles and the relative mass
bound on those very same rectangles, for every original label. -/
public theorem FitsStages.rectangles (c : FitsStages r b a ε) (e : ε < 1/4)
    (d : MarkedBlock r b m n x ψ φ s G k P) (p : 2 ≤ m)
    (h : AtStage S x ψ φ s G k 0) (l : u ≤ 8*(m+1)) :
    ∃ T : Layout (Fin (m+1)), AtStage T x ψ φ s G k u ∧
      (∀ i, T.chart i 0 = (quad x)^[i.val] 0) ∧
      ∃ _ : Fintype (Lane T),
      (Fintype.card (Lane T) : ℝ) ≤ 16/5 * (m+1 : ℕ) ∧
      (∀ i, (m+1 : ℕ)*((1-2*ε)^2*S.width i/4 - 2*Real.exp π) ≤
        ∑ v : Lane T, volume.real v.rep.rectangle) ∧
      (∀ v : Lane T, ContinuousOn v.rep.start.chart v.rep.box ∧
        InjOn v.rep.start.chart v.rep.box) ∧
      Pairwise (fun v w : Lane T =>
        Disjoint (v.rep.start.chart '' v.rep.box) (w.rep.start.chart '' w.rep.box)) := by
  obtain ⟨T,v,j,w,f,n,w₀,m₀,g⟩ := d.block.rectangles p l
  have t : AtStage T x ψ φ s G k u := ⟨v,j⟩
  exact ⟨T,t,w,f,n,c.length e d p h l t w₀,m₀,g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
