module

public import MandelbrotArea.DiskRimInside
public import MandelbrotArea.DiskRimAgree
public import MandelbrotArea.DiskRimBad
public import MandelbrotArea.DiskRimOuter
public import MandelbrotArea.DiskRimPoint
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
# Regularity and exact agreement on the rims at all stages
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

/-- On a retained rim both iterates land on the same target rim and
agree pointwise. The polynomial is regular even at these endpoints. -/
public theorem Layered.rim (l : Layered m x P ψ φ s G k h D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : h ≤ 8*(m+1)) (p : j ≤ h) (r : i ≤ m)
    (b : (P ∘ quad x)^[j] a = (quad x)^[i] 0) (u : z ∈ frontier (D a)) :
    (P ∘ quad x)^[j] z = (quad x)^[j] z ∧
      (quad x)^[j] z ∈ frontier (hole m x ψ φ s G k (h-j) i) ∧
      deriv ((quad x)^[j]) z ≠ 0 := by
  have c : a ∈ markSet m x P j := ⟨i,r,b.symm⟩
  obtain ⟨w,o⟩ := l.rim_off d p c u
  obtain ⟨f,q⟩ := l.agree_off d v p o
  refine ⟨f,⟨subset_closure (l.mapsTo_hole (.inl rfl) p r b w),?_⟩,
    rawBad_regular (fun y => o (l.bad_inside d v p y))⟩
  exact fun t => q (interior_mono (show hole m x ψ φ s G k (h-j) i ⊆
    holes m x ψ φ s G k (h-j) from fun _ m₁ => mem_iUnion₂.mpr ⟨i,r,m₁⟩) t)

/-- At every earlier stage the polynomial and pushed map also agree
at points on the final rims, including disks not yet retained. -/
public theorem Layered.rim_all (l : Layered m x P ψ φ s G k h D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (v : h ≤ 8*(m+1)) (p : j ≤ h)
    (w : a ∈ markSet m x P h) (u : z ∈ frontier (D a)) :
    (P ∘ quad x)^[j] z = (quad x)^[j] z ∧ deriv ((quad x)^[j]) z ≠ 0 := by
  have o := (l.rim_off d le_rfl w u).2
  have t : z ∉ interior (keptDisks m x P j D) :=
    fun y => o (interior_mono (kept_mono d.cycle p D) y)
  exact ⟨(l.agree_off d v p t).1,rawBad_regular (fun y => t (l.bad_inside d v p y))⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
