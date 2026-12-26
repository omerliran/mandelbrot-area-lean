module

public import MandelbrotArea.SewPieceMain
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
# Propagating a marked path assertion over compact contact times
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
  {Q : ℝ → ℂ → Prop} {s₁ s₂ : ℝ}

/-- Subdivide a closed piece at any contact time. -/
public theorem CutPiece.prefix (h : CutPiece K M D L α β a b)
    (r : τ ∈ Icc α β) (l : DiskHit M D L τ y) :
    CutPiece K M D L α τ a y :=
  h.part le_rfl r.1 r.2 h.left l

public theorem CutPiece.between (h : CutPiece K M D L α β a b)
    (r : s₁ ∈ Icc α β) (t : s₂ ∈ Icc α β) (m : s₁ ≤ s₂)
    (l : DiskHit M D L s₁ y) (u : DiskHit M D L s₂ z) :
    CutPiece K M D L s₁ s₂ y z :=
  h.part r.1 m t.2 l u

public theorem DiskCollar.op (h : DiskCollar M D a U C) : IsOpen U := by
  have k := h.chart.diskMap
  have i := k.openImage disk isOpen_ball Subset.rfl
  rwa [k.bij.image_eq] at i

/-- The contact times in a connector, with their unique common label. -/
@[expose] public def connectorHits (M : Set ℂ) (D : ℂ → Set ℂ) (L : ℝ → ℂ)
    (α β : ℝ) (a : ℂ) := {s ∈ Icc α β | DiskHit M D L s a}

public theorem DiskCollar.contract_inside (d : DiskCollar M D a U C)
    (h : CutPiece K M D L α β a a) (e : K ⊆ M) (n : a ∉ K)
    (v : ∀ s ∈ Icc α β, L s ∈ U) :
    Same K (h.path cL f p e) (ContinuousMap.const I a) :=
  disk_loop_contract d.chart.diskMap (d.no_kept (f.layer.mono p) e n)
    (h.inside d v cL f p e).2 h.zero h.one

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
