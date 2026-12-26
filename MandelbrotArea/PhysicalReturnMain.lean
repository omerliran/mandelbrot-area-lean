module

public import MandelbrotArea.PhysicalReturnBasic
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
# Uniform physical room for sufficiently accurate marked blocks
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

/-- Apply the same clearance constant to the source ball and the gap.
The constants depend only on the fixed ceiling and its choice of cut. -/
public theorem ReturnStrip.room
    (scale : RoomScale B t N L)
    (d : ReturnStrip S x (T.island 0) (t*S.width 0) H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P) (p : 2 ≤ m) (u : δ ≤ 1/2)
    (v₀ : AtStage S x ψ φ s G k 0)
    (c₀ : ∀ i, S.chart i 0 = (quad x)^[i.val] 0)
    (v : AtStage T x ψ φ s G k (m+1))
    (fit : FitsStages δ b θ ε) (a₁ : ThinEnds S T c ε)
    (b₀ : ε ≤ clearance N/4) (z₀ : S.width 0 ≤ B) :
    HasRoom (clearance L) (2*Real.exp (2*π)/clearance L) m x (T.island 0) := by
  have q := scale.cut (S.width_pos 0) z₀
  have a := d.folded a₀ v₀ v a₁ q b₀
  have e := d.source ⟨_,T.closedChart 0⟩
  refine ⟨_,_,d.apart a₀ p v₀ c₀ v fit a₁ q b₀,(d.pair.sets d.inv).2.1,?_,?_,?_⟩
  · rw [e]
    exact scale.inside (S.width_pos 0) z₀ scale.inner
      (d.end_of_double ⟨_,T.closedChart 0⟩) (v.contains_zero a₀)
  · apply S.outer_radius 0 (v₀.initial_zero a₀) q
    rw [v.last_center]
    exact v₀.center_size a₀ u
  rw [e]
  exact fun _ j => a.margin j

public theorem RoomScale.has_room
    (scale : RoomScale B t N L) (u : δ ≤ 1/2)
    (fit : FitsStages δ b θ (clearance N/4)) (z₀ : InitialCeiling B δ b)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P) (p : 2 ≤ m) :
    HasRoom (clearance L) (2*Real.exp (2*π)/clearance L) m x
      (Windows.piece m x ψ φ s G 0 (k+1)) := by
  obtain ⟨S,v₀,c₀⟩ := stage_exists a₀.block p (show 0 ≤ 8*(m+1) by omega)
  obtain ⟨T,v,_,a₁⟩ := fit.find_stage a₀ p v₀ c₀ (show m+1 ≤ 8*(m+1) by omega)
  have bound := z₀ a₀ p S v₀ c₀ 0
  have q := scale.cut (S.width_pos 0) bound
  obtain ⟨H,g,d⟩ := (v₀.return_pair v a₀
    (q.half.trans (half_lt_self one_pos)).le).lift q.pos q.half
  rw [← v.last_center]
  exact d.room scale a₀ p u v₀ c₀ v fit a₁ le_rfl bound

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
