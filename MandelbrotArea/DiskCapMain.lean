module

public import MandelbrotArea.DiskCapEnds
public import MandelbrotArea.DiskCapMiss
public import MandelbrotArea.DiskCapInterior
public import MandelbrotArea.DiskCapChosen
public import MandelbrotArea.DiskCapChange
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
# One family of marked caps through every stage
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

/-- At each unmarked tip the same radius avoids all the other
marks. At an earlier stage one can simply drop some of the marks. -/
public theorem DiskFrames.openCap (f : DiskFrames M D χ) (u : a ∈ M)
    (v : z ∈ D a) (e : z ≠ a) : OpenCap M (D a) a (f.cap a z) :=
  ⟨f.cap_start u v, f.cap_inside u v, fun _ w => f.cap_miss u v e w⟩

/-- The path used for an actual traversal may meet marks that have
already been filled. Its middle only has to avoid the retained marks. -/
public theorem DiskFrames.join (f : DiskFrames M D χ) (r : K ⊆ M)
    (u : a ∈ K) (v : b ∈ K) (l : CapMiddle K (D a) (D b) η) :
    CapJoin K (D a) (D b) a b (f.cap a (η 0)) η (f.cap b (η 1)) := by
  have e : η 0 ≠ a := fun w => l.miss 0 (w.symm ▸ u)
  have g : η 1 ≠ b := fun w => l.miss 1 (w.symm ▸ v)
  exact ⟨(f.openCap (r u) l.left e).change r Subset.rfl,
    (f.openCap (r v) l.right g).change r Subset.rfl,
    f.cap_tip (r u) l.left, f.cap_tip (r v) l.right, l.miss⟩

/-- The same caps, including their tips, are inside the correct
inverse target islands for every retained pair of marks. -/
public theorem Layered.join (l : Layered m x P ψ φ s G k h D)
    (c : Cycles m x P) (f : DiskFrames (markSet m x P h) D χ)
    (p : j ≤ h) (g : AtStage B x ψ φ s G k (h-j)) (w : B.marks = labels m x)
    {i₁ i₂ : Fin (m+1)}
    (e : (P ∘ quad x)^[j] a = (quad x)^[i₁.val] 0)
    (q : (P ∘ quad x)^[j] b = (quad x)^[i₂.val] 0)
    (u : CapMiddle (markSet m x P j) (D a) (D b) η) :
    CapJoin ((P ∘ quad x)^[j] ⁻¹' B.marks) ((P ∘ quad x)^[j] ⁻¹' B.island i₁)
      ((P ∘ quad x)^[j] ⁻¹' B.island i₂) a b (f.cap a (η 0)) η (f.cap b (η 1)) := by
  have sa := Nat.le_of_lt_succ i₁.isLt
  have sb := Nat.le_of_lt_succ i₂.isLt
  have t := f.join (markSet_mono c p) (a := a) (b := b)
    ⟨i₁.val,sa,e.symm⟩ ⟨i₂.val,sb,q.symm⟩ u
  rw [w,g.2 i₁,g.2 i₂]
  exact t.change Subset.rfl (l.mapsTo_hole (.inr rfl) p sa e)
    (l.mapsTo_hole (.inr rfl) p sb q)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
