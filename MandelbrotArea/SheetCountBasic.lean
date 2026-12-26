module

public import MandelbrotArea.TipCountMain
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
# Sheets accessible over one lifted end from a prescribed inverse mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}

/-- A physical sheet reachable from the given inverse mark over
the indicated target end. Only one reachable low point is required. -/
public structure FromMark (Q G : ℂ → ℂ) (X : Side S) (r : ℝ) (a : ℂ) : Prop where
  sheet : PhysicalSheet S Q G
  mark : Q a ∈ S.marks
  cap : ∃ i z γ, X.atLabel i ∧ z ∈ X.lowBand r ∧
    OpenCap (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) a γ ∧ γ 1 = G z

/-- A sheet is counted by its restriction to the open disk. -/
@[expose] public def sheetSet (Q : ℂ → ℂ) (X : Side S) (r : ℝ) (a : ℂ) :
    Set (↥disk → ℂ) :=
  {f | ∃ G, FromMark Q G X r a ∧ (fun z : ↥disk => G z) = f}

public theorem FullClass.fromMark (h : FullClass Q G X Y r τ) (d : PhysicalSheet S Q G) :
    FromMark Q G X r (τ 0) := by
  obtain ⟨i,_,k,_,γ,_,_,v,t,l,e,_⟩ := h.caps
  exact ⟨d,h.first,i,v 0,γ,k,l.left,t.first,t.start.trans (e 0)⟩

public theorem FromMark.mem (h : FromMark Q G X r a) :
    (fun z : ↥disk => G z) ∈ sheetSet Q X r a := ⟨G,h,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
