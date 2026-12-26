module

public import MandelbrotArea.SewClockMain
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
# Physical segments with forgotten endpoints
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

/-- A closed contact-to-contact piece. Its middle avoids the marks K
that remain after filling. The contact centers themselves may have
been forgotten, and the two contact times may coincide. -/
public structure CutPiece (K M : Set ℂ) (D : ℂ → Set ℂ) (L : ℝ → ℂ)
    (α β : ℝ) (a b : ℂ) : Prop where
  left : DiskHit M D L α a
  right : DiskHit M D L β b
  le : α ≤ β
  miss : ∀ s ∈ Icc α β, L s ∉ K

/-- The same radius works even at the center of a filled disk. -/
public theorem DiskFrames.filledCap (f : DiskFrames N D χ) (u : a ∈ N) (v : z ∈ D a)
    (k : z ∉ K) (q : K ⊆ N) : OpenCap K (D a) a (f.cap a z) := by
  by_cases h : a ∈ K
  · exact (f.openCap u v (fun e => k (e.symm ▸ h))).change q Subset.rfl
  refine ⟨f.cap_start u v,f.cap_inside u v,?_⟩
  intro t _ w
  have r : f.cap a z t ∈ D a ∩ N := ⟨f.cap_inside u v t,q w⟩
  rw [f.layer.isolated u] at r
  exact h (mem_singleton_iff.mp r ▸ w)

@[expose] public def CutPiece.arc (d : CutPiece K M D L α β a b)
    (cL : ContinuousOn L (Icc 0 1)) : C(I,ℂ) :=
  leafArc cL d.left.time.1 d.le d.right.time.2

public theorem CutPiece.caps (d : CutPiece K M D L α β a b)
    (cL : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) (e : K ⊆ M) :
    CapJoin K (D a) (D b) a b (f.cap a (L α)) (d.arc cL) (f.cap b (L β)) :=
  ⟨f.filledCap (p d.left.mark) d.left.point (d.miss _ (left_mem_Icc.mpr d.le)) (e.trans p),
   f.filledCap (p d.right.mark) d.right.point (d.miss _ (right_mem_Icc.mpr d.le)) (e.trans p),
   (f.cap_tip (p d.left.mark) d.left.point).trans (congrArg L (leafTime_zero α β)).symm,
   (f.cap_tip (p d.right.mark) d.right.point).trans (congrArg L (leafTime_one α β)).symm,
   fun t => d.miss _ (leafTime_closed d.le t)⟩

@[expose] public def CutPiece.path (d : CutPiece K M D L α β a b)
    (cL : ContinuousOn L (Icc 0 1)) (f : DiskFrames N D χ) (p : M ⊆ N) (e : K ⊆ M) :=
  (d.caps cL f p e).path

public theorem CutPiece.zero (d : CutPiece K M D L α β a b) :
    d.path cL f p e 0 = a := (d.caps cL f p e).zero

public theorem CutPiece.one (d : CutPiece K M D L α β a b) :
    d.path cL f p e 1 = b := (d.caps cL f p e).one

public theorem CutPiece.clear (d : CutPiece K M D L α β a b) :
    ClearArc K (d.path cL f p e) := (d.caps cL f p e).avoids

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
