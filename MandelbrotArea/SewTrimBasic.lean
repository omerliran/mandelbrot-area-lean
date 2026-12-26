module

public import MandelbrotArea.SewBlockMain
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
# Realization between the first and last significant gap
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
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}

/-- A physical span after removing its outer connectors. Inside
the span there are no contacts with the surviving disks. -/
public structure ActiveSpan (f : DiskFrames N D χ) (p : M ⊆ N)
    (cL : ContinuousOn L (Icc 0 1)) (i : K ⊆ M) (α β : ℝ)
    (a b : ℂ) (γ : C(I,ℂ)) : Prop where
  piece : CutPiece K M D L α β a b
  lt : α < β
  clear : ∀ s ∈ Ioo α β, ∀ z ∈ K, L s ∉ D z
  same : Same K (piece.path cL f p i) γ

public theorem ActiveSpan.ends (d : ActiveSpan f p cL e α β a b γ) :
    γ 0 = a ∧ γ 1 = b :=
  ⟨d.same.zero.trans d.piece.zero,d.same.one.trans d.piece.one⟩

public theorem ActiveSpan.gap (d : ActiveSpan f p cL e α β a b γ)
    (l : a ∈ K) (r : b ∈ K) :
    DiskGap K D L α β a b :=
  ⟨⟨d.piece.left.time,l,d.piece.left.point⟩,
   ⟨d.piece.right.time,r,d.piece.right.point⟩,d.lt,d.clear⟩

public theorem ActiveSpan.at_gap (d : ActiveSpan f p cL e α β a b γ)
    (g : DiskGap K D L α β a b) :
    Same K (g.path cL f (e.trans p)) γ := by
  have t := d.same
  rw [d.piece.at_gap g (e.trans p)] at t
  exact t

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
