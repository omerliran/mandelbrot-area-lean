module

public import MandelbrotArea.DoubleReturnFibers
public import MandelbrotArea.DoubleReturnSource
public import MandelbrotArea.DoubleReturnIterate
public import MandelbrotArea.DoubleReturnIntermediate
public import MandelbrotArea.DoubleReturnWindow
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
# The doubled physical end and its separated intermediate images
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

public theorem ReturnStrip.end_of_double (d : ReturnStrip S x K h H g)
    (c₀ : ∃ Q, ClosedChart Q K) : StripEnd g K (2*S.width 0) :=
  ⟨c₀,(d.double c₀).pos,d.over.map.reg,d.over.map.ne,fun _ j => d.misses j,
    fun z j => by simpa using (d.double c₀).step z j,d.near,
    fun a b => d.fibers c₀ a b⟩

public theorem ReturnStrip.folded (d : ReturnStrip S x (T.island 0) h H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P)
    (v₀ : AtStage S x ψ φ s G k 0)
    (v : AtStage T x ψ φ s G k (m+1))
    (a₁ : ThinEnds S T c ε)
    (q : RoomCut (S.width 0) h r N L) (b₀ : ε ≤ clearance N/4) :
    FoldedEnd S T 0 g h r N L :=
  ⟨q,⟨_,_,a₁,b₀⟩,d.end_of_double ⟨_,T.closedChart 0⟩,d.into a₀ v₀ v⟩

public theorem ReturnStrip.outside (d : ReturnStrip S x (T.island 0) h H g)
    (a₀ : MarkedBlock δ b m n x ψ φ s G k P)
    (v₀ : AtStage S x ψ φ s G k 0)
    (v : AtStage T x ψ φ s G k (m+1))
    {A : Layout (Fin (m+1))} (t₀ : AtStage A x ψ φ s G k (m+1-i))
    (a₁ : ThinEnds S A c ε)
    (q : RoomCut (S.width 0) h r N L) (b₀ : ε ≤ clearance N/4)
    (l : 0 < i) (p : i ≤ m) :
    Disjoint ((quad x)^[i] '' chosenSource x (S.pool 0 h) H) (S.pool 0 h) := by
  have j := v₀.next_pool t₀ l p a₀ v
  obtain ⟨e,u₀⟩ := d.advance i
  rw [j] at e
  have y : (⟨i,Nat.lt_succ_of_le p⟩ : Fin (m+1)) ≠ 0 := by
    intro b
    exact l.ne' (congrArg Fin.val b)
  have a₂ : ∃ Q, ClosedChart Q (T.island 0) := ⟨_,T.closedChart 0⟩
  rw [d.source a₂,image_filled,j]
  refine a₁.intermediate q b₀ y (t₀.disjoint_islands a₀) e u₀
    (d.along a₀ v₀ t₀ (Nat.le_succ_of_le p)) (d.double a₂).pos ?_
  intro z m₀
  simp only [comp_apply,(d.double a₂).step z m₀,Complex.ofReal_zero,add_zero]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
