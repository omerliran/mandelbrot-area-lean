module

public import MandelbrotArea.DiskPairMain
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
# One disk per marked point under pullback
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

/-- Each mark has its own analytic disk. No conditions are placed on
the value of D away from the specified index set. -/
public structure DiskLayer (M : Set ℂ) (D : ℂ → Set ℂ) : Prop where
  pointed : ∀ a ∈ M, PointedChart (D a) a
  apart : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (D a) (D b)

/-- One common choice of sign for both preimages over each label. -/
@[expose] public def signedLayer (x : ℂ) (P : ℂ ≃ₜ ℂ) (J : ℂ → Set ℂ)
    (u : ℂ → ℂ) (a : ℂ) :=
  signDisk (J ((P ∘ quad x) a)) (u ((P ∘ quad x) a)) a

/-- The two preimage formulas keep the pushed map on the labels. -/
public structure DiskLink (x : ℂ) (P : ℂ ≃ₜ ℂ) (M : Set ℂ)
    (D E : ℂ → Set ℂ) : Prop where
  lift : ∀ a, (P ∘ quad x) a ∈ M → DiskPair x P (D ((P ∘ quad x) a))
    ((P ∘ quad x) a) (E a) a
  raw : ∀ b ∈ M, ∀ z, quad x z ∈ D b ↔ ∃ a, (P ∘ quad x) a = b ∧ z ∈ E a
  pushed : ∀ b ∈ M, ∀ z, (P ∘ quad x) z ∈ D b ↔ ∃ a, (P ∘ quad x) a = b ∧ z ∈ E a

/-- Primary disks at the prescribed depth are unchanged. -/
@[expose] public def HasPrimaries (m : ℕ) (x : ℂ) (ψ φ : ℂ → ℂ) (s : ℝ)
    (G : ℕ → ℂ → ℂ) (k h : ℕ) (D : ℂ → Set ℂ) :=
  ∀ i ≤ m, D ((quad x)^[i] 0) = hole m x ψ φ s G k h i

public theorem DiskLayer.unique (p : DiskLayer M D) (k : a ∈ M) (t : b ∈ M)
    (u : z ∈ D a) (v : z ∈ D b) : a = b :=
  of_not_not fun n => disjoint_left.mp (p.apart a k b t n) u v

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
