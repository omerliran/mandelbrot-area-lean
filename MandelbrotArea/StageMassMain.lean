module

public import MandelbrotArea.StageMassRect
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
# A uniform relative mass bound on physical rectangles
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
/-- One accuracy, chosen only from the weak data and a height
tolerance, gives the mass lower bound uniformly through eight
returns. The initial label may be chosen after the rectangles. -/
public theorem choose_relative_mass (b : Sizes) (h : 0 < ε) (e : ε < 1/4) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ r ≤ 1/2 ∧ FitsStages r b a ε ∧
      ∀ {m n k : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {s : ℝ} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ},
      MarkedBlock r b m n x ψ φ s G k P → 2 ≤ m →
      ∀ S : Layout (Fin (m+1)), AtStage S x ψ φ s G k 0 →
      ∀ {u : ℕ}, u ≤ 8*(m+1) →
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
  obtain ⟨a,r,v,w,l,t⟩ := fits_stages b h e
  refine ⟨a,r,v,w,l,t,?_⟩
  intro m n k x ψ φ s G P d p S v₀ u q
  exact t.rectangles e d p v₀ q

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
