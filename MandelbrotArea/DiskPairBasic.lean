module

public import MandelbrotArea.TraceScanCodes
public import MandelbrotArea.ClosedChartSquare
public import MandelbrotArea.AnalyticPiecePointed
public import MandelbrotArea.FiniteExteriorSigns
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
# A marked analytic disk and its two preimage signs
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

/-- A closed analytic disk with its specified interior mark. -/
@[expose] public def PointedChart (K : Set ℂ) (a : ℂ) :=
  ∃ C, ClosedChart C K ∧ C 0 = a

/-- One sign is chosen over the target disk Y. The critical preimage
is one symmetric disk, otherwise the signs give disjoint disks. The
pushed map controls the center labels and the raw map controls area. -/
public structure DiskPair (x : ℂ) (P : ℂ ≃ₜ ℂ) (Y : Set ℂ) (b : ℂ)
    (K : Set ℂ) (a : ℂ) : Prop where
  chart : PointedChart K a
  label : (P ∘ quad x) a = b
  onto : quad x '' K = Y
  stable : P ⁻¹' Y = Y
  central : a = 0 → Neg.neg ⁻¹' K = K
  apart : a ≠ 0 → Disjoint K (Neg.neg ⁻¹' K)

/-- Select the disk corresponding to a specified inverse mark. -/
@[expose] public def signDisk (K : Set ℂ) (a z : ℂ) :=
  if z = a then K else Neg.neg ⁻¹' K

public theorem PointedChart.interior (u : PointedChart K a) : a ∈ interior K := by
  obtain ⟨C,d,rfl⟩ := u
  rw [← d.inside]
  exact mem_image_of_mem C (mem_ball_self one_pos)

public theorem PointedChart.compact (u : PointedChart K a) : IsCompact K := by
  obtain ⟨_,d,_⟩ := u
  exact d.compact

public theorem quad_even (x a : ℂ) : quad x (-a) = quad x a := by
  simp [quad]

public theorem DiskPair.signs (p : DiskPair x P Y b K a) (h : (P ∘ quad x) z = b) :
    z = a ∨ z = -a :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel
    (show z^2+x = a^2+x from P.injective (h.trans p.label.symm)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
