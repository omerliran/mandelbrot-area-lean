module

public import MandelbrotArea.DiskGapMain
public import MandelbrotArea.CapClockSeams
public import MandelbrotArea.PathRejectBasic
public import MandelbrotArea.ClosedChartRoom
public import MandelbrotArea.FiniteExteriorCycles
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
# Significance of the actual marked paths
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

/-- An open chart about one disk that avoids all the other closed
disks. The lower bound on gap length need only work for this leaf. -/
public structure DiskCollar (M : Set ℂ) (D : ℂ → Set ℂ)
    (a : ℂ) (U : Set ℂ) (C : ℂ → ℂ) : Prop where
  chart : CapChart M U a C
  contains : D a ⊆ U
  disjoint : ∀ b ∈ M, b ≠ a → Disjoint U (D b)

/-- The actual path of a gap is significant if its marked class
cannot be put into arbitrarily small neighborhoods of the start. -/
@[expose] public def DiskGap.essential (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) :=
  ¬ Peripheral M (g.path c f p)

public theorem DiskGap.of_ne (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) (e : a ≠ b) :
    g.essential c f p := by
  intro h
  exact e ((g.join c f p).zero.symm.trans (h.equal.trans (g.join c f p).one))

public theorem DiskGap.significant (g : DiskGap (markSet m x P j) D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (l : Layered m x P ψ φ s G k h D)
    (t : Cycles m x P) (f : DiskFrames (markSet m x P h) D χ)
    (p : j ≤ h) (v : AtStage B x ψ φ s G k (h-j)) (w : B.marks = labels m x)
    (r : g.essential c f (markSet_mono t p)) :
    Significant B (P ∘ quad x)^[j] L (Ioo α β) (g.path c f (markSet_mono t p)) := by
  refine ⟨g.run c l t f p v w,g.interval,?_⟩
  rw [w]
  exact r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
