module

public import MandelbrotArea.PhysicalSheetMain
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
# Preserving the marked class of the first tip track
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
  {K L : Set ℂ} {H F : I × I → ℂ} {f : ℂ → ℂ} {A : I × ℂ → ℂ}

/-- Track of the initial tip of the compact middle as it moves. -/
@[expose] public def TipSquare.track (h : TipSquare M U V η ξ F) : C(I,ℂ) :=
  ⟨fun t => F (t,0),h.cont.comp (continuous_id.prodMk continuous_const)⟩

/-- Clearance preserving the open pools, the indicated exterior
compact subset and the marked classes of tracks between its points. -/
public structure TipClearance (S : Layout Idx) (K L : Set ℂ) (r : ℝ) (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  fixed : EqOn f id L
  clear : MapsTo f K S.region
  pool : ∀ i, MapsTo f (S.pool i r) (S.pool i r)
  same : ∀ γ η : C(I,ℂ), (∀ t, γ t ∈ K) → γ 0 ∈ L → γ 1 ∈ L →
    (∀ t, η t = f (γ t)) → Same S.marks γ η

@[expose] public def Clearance.traceSet (A : I × ℂ → ℂ) (K : Set ℂ) :=
  A '' (univ ×ˢ K)

/-- The final image must be kept fixed by the second clearance. -/
@[expose] public def Clearance.keep (A : I × ℂ → ℂ) (K L : Set ℂ) :=
  L ∪ (fun z => A (1,z)) '' K

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
