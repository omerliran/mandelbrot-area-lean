module

public import MandelbrotArea.DiskVisitMain
public import MandelbrotArea.TraceScanBasic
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
# The ordered word of all significant physical gaps
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}

/-- Record the actual paths of the nonperipheral gaps in time order,
including the connectors preceding them and the final connector.
The two endpoints of each connector have the same contact label. -/
public inductive PhysicalWord (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) : ℝ → ℂ → ℝ → ℂ → List C(I,ℂ) → Prop
  | nil {α β : ℝ} {a : ℂ} (u : Connector f p cL α β a) :
      PhysicalWord f p cL α a β a []
  | cons {α β α₁ β₁ : ℝ} {a b y : ℂ} {ω : List C(I,ℂ)}
      (u : Connector f p cL α α₁ a) (g : DiskGap M D L α₁ β₁ a y)
      (e : g.essential cL f p) (rest : PhysicalWord f p cL β₁ y β b ω) :
      PhysicalWord f p cL α a β b (g.path cL f p :: ω)

public theorem PhysicalWord.ends (v : PhysicalWord f p cL α a β b ω) :
    DiskHit M D L α a ∧ DiskHit M D L β b ∧ α ≤ β := by
  induction v with
  | nil u => exact ⟨u.left,u.right,u.le⟩
  | cons u g _ _ ih =>
    exact ⟨u.left,ih.2.1,u.le.trans (g.lt.le.trans ih.2.2)⟩

public theorem DiskGap.path_zero (g : DiskGap M D L α β a b) :
    g.path cL f p 0 = a := (g.join cL f p).zero

public theorem DiskGap.path_one (g : DiskGap M D L α β a b) :
    g.path cL f p 1 = b := (g.join cL f p).one

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
