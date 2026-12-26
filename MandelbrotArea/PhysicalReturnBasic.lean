module

public import MandelbrotArea.DoubleReturnMain
public import MandelbrotArea.FoldedRoomTower
public import MandelbrotArea.PairGeometryStage
public import MandelbrotArea.VisitWidthUniform
public import MandelbrotArea.RoundBoundMain
public import MandelbrotArea.RoomScaleInside
public import MandelbrotArea.RoomScaleExist
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A separated quadratic-like return in the physical plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {m n k u i j : ℕ} {x a z y : ℂ} {ψ φ : ℂ → ℂ}
  {δ h s : ℝ} {b : Sizes} {G : ℕ → ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
  {S T : Layout (Fin (m+1))} {K U V D W : Set ℂ} {H F Q : ℂ → ℂ}
  {α β : ℂ → ℂ} {t : ℝ} {g : ℂ → ℂ}
  {f : ℂ → ℂ} {w : ℂ}
  {B C : ℝ} {L N : ℕ} {r ε : ℝ}
  {c : Fin (m+1) → ℝ}
variable {θ : ℝ}

/-- At the selected height the full return has degree two and the whole
tower of intermediate iterates is separated. -/
public theorem ReturnStrip.apart (d : ReturnStrip S x (T.island 0) h H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P) (p : 2 ≤ m)
    (v₀ : AtStage S x ψ φ s G k 0)
    (c₀ : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (v : AtStage T x ψ φ s G k (m+1))
    (fit : FitsStages δ b θ ε) (a₁ : ThinEnds S T c ε)
    (q : RoomCut (S.width 0) h r N L) (b₀ : ε ≤ clearance N/4) :
    ApartReturn m x (chosenSource x (S.pool 0 h) H) (S.pool 0 h) := by
  have a := d.folded a₀ v₀ v a₁ q b₀
  have e := d.source ⟨_,T.closedChart 0⟩
  have u : IsCompact (closure (chosenSource x (S.pool 0 h) H)) := by
    rw [e]
    exact a.compact
  have w₀ : closure (chosenSource x (S.pool 0 h) H) ⊆ S.pool 0 h := by
    rw [e]
    exact a.enclosed
  have m₀ := d.pair.quadratic d.inv d.pos d.small u w₀
  have o : ∀ i, 0 < i → i ≤ m →
      Disjoint ((quad x)^[i] '' chosenSource x (S.pool 0 h) H) (S.pool 0 h) := by
    intro i l j
    obtain ⟨A,t₀,_,t₁⟩ := fit.find_stage a₀ p v₀ c₀ (show m+1-i ≤ 8*(m+1) by omega)
    exact d.outside a₀ v₀ v t₀ t₁ q b₀ l j
  exact ⟨m₀,tower_separate (quad x) m₀.maps o,o⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
