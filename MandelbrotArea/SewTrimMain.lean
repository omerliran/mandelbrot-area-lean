module

public import MandelbrotArea.SewTrimSingle
public import MandelbrotArea.SewTrimClear
public import MandelbrotArea.SewTrimPin
public import MandelbrotArea.SewTrimSignificant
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
# Sewing a physical interval after removing its two outer connectors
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

/-- Inside the span only the intermediate junction can disappear.
Its entire connector is contractible after passing to the retained marks. -/
public theorem ActiveSpan.cons (g : DiskGap M D L α α₁ a y)
    (u : Connector f p cL α₁ β₁ y) (k : M.Finite) (i : K ⊆ M)
    (na : y ∉ K) (d : ActiveSpan f p cL i β₁ β y b η)
    (q : g.path cL f p 1 = η 0) :
    ActiveSpan f p cL i α β a b (splice (g.path cL f p) η q) := by
  have h := ActiveSpan.single (f := f) (p := p) (cL := cL) g i
  have c := u.cut k i na
  have r := h.piece.append c
  have a' := r.append d.piece
  refine ⟨a', g.lt.trans_le (u.le.trans d.lt.le), d.join_clear g u k i na, ?_⟩
  have t := (h.piece.unchanged c r na (u.contract k i na c)).trans h.same
  exact (r.split d.piece a' na cL f p i).trans
    (t.splice d.same _ q (by rwa [r.one]))

/-- Trim precisely the two outer connectors. The span between them
realizes the right-associated splice of the given block. -/
public theorem PhysicalWord.trim_block
    (v : PhysicalWord f p cL α a β b ω)
    (k : M.Finite) (i : K ⊆ M) (h : SewBlock (M \ K) ω γ) :
    ∃ s t, Connector f p cL α s a ∧ Connector f p cL t β b ∧
      ActiveSpan f p cL i s t a b γ := by
  induction v generalizing γ with
  | nil => cases h
  | cons u g _ v ih =>
    rcases h.cases_cons with ⟨rfl,rfl⟩ | ⟨η,tail,j,q,rfl⟩
    · obtain ⟨rfl,w⟩ := PhysicalWord.nil_iff.mp v
      exact ⟨_,_,u,w,.single g i⟩
    obtain ⟨s,t,w,r,d⟩ := ih tail
    exact ⟨_,t,u,r,d.cons g w k i (g.path_one ▸ j.2) q⟩

/-- Every essential coarse gap is a nonempty contiguous block of
fine gaps, up to homotopy relative to the surviving marks. -/
public theorem DiskGap.block (g : DiskGap K D L α β a b)
    (i : K ⊆ M) (k : M.Finite)
    (v : PhysicalWord f p cL α a β b ω)
    (h : g.essential cL f (i.trans p)) :
    ∃ γ, SewBlock (M \ K) ω γ ∧ Same K (g.path cL f (i.trans p)) γ := by
  obtain ⟨γ,t,-⟩ := v.block_of_clear (v.no_empty g i k h) i g.clear
  obtain ⟨s,r,u,w,d⟩ := v.trim_block k i t
  exact ⟨γ,t,g.pin i u w d⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
