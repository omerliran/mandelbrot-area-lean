module

public import MandelbrotArea.AnalyticPieceSystem
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Ray.Analytic.Log
public import Ray.Analytic.Analytic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MandelbrotArea.SquaringChart
public import MandelbrotArea.DiskLift

/-!
# Disjoint rectangles for the primary return disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open MandelbrotArea.Periods.Parapuzzle MandelbrotArea.Periods.Renorm.Coverage.Surface Polynomial
open scoped ComplexConjugate unitInterval
variable {m n k j i : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ} {r s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ}

/-- Long passages in the exterior of the actual primary disks.
This works for every finite stage through the eight prescribed turns.
The only size condition is that the cycle has at least three labels. -/
public theorem Block.rectangles (a : Block r b m n x ψ φ s G k)
    (p : 2 ≤ m) {u : ℕ} (q : u ≤ 8*(m+1)) :
    ∃ S : Layout (Fin (m+1)), S.region = (holes m x ψ φ s G k u)ᶜ ∧
      (∀ i, S.chart i '' closedBall 0 1 = hole m x ψ φ s G k u i.val) ∧
      (∀ i, S.chart i 0 = (quad x)^[i.val] 0) ∧
      ∃ _ : Fintype (Lane S),
      (Fintype.card (Lane S) : ℝ) ≤ 16/5 * (m+1 : ℕ) ∧
      (∑ i, S.width i) / 2 - 2 * Real.exp π * (m+1 : ℕ) ≤
        ∑ j : Lane S, volume.real j.rep.rectangle ∧
      (∀ j : Lane S, ContinuousOn j.rep.start.chart j.rep.box ∧
        InjOn j.rep.start.chart j.rep.box) ∧
      Pairwise (fun a b : Lane S =>
        Disjoint (a.rep.start.chart '' a.rep.box) (b.rep.start.chart '' b.rep.box)) := by
  obtain ⟨D,d,e,f⟩ := a.hole_system q
  obtain ⟨S,t,h,y,l,w,c,i⟩ := D.rectangles (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at l w
  exact ⟨S,t.trans d,by rw [h]; exact e,by rw [h]; exact f,y,l,w,c,i⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
