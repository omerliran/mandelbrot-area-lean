module

public import MandelbrotArea.DiskVisitFirst
public import MandelbrotArea.DiskVisitLast
public import MandelbrotArea.DiskVisitLeast
public import MandelbrotArea.DiskVisitFewer
public import MandelbrotArea.DiskVisitQuiet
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
# Every contact change gives a significant gap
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

/-- The first change of disk is preceded by a genuine open gap.
There need not be a next contact time after the starting time. -/
public theorem DiskLayer.change_gap (d : DiskLayer M D) (k : M.Finite)
    (cL : ContinuousOn L (Icc 0 1)) (v : DiskHit M D L α a)
    (w : DiskHit M D L β b) (r : α ≤ β) (e : b ≠ a) :
    ∃ α₁ β₁ y, α ≤ α₁ ∧ β₁ ≤ β ∧ y ≠ a ∧ DiskGap M D L α₁ β₁ a y ∧
      ∀ t ∈ Ico α β₁, ∀ z, DiskHit M D L t z → z = a := by
  obtain ⟨β₁,y,t,u,o,n⟩ := d.first_in k cL (K := M \ {a}) sdiff_subset r w ⟨w.mark,e⟩
  have m : ∀ t ∈ Ico α β₁, ∀ z, DiskHit M D L t z → z = a := by
    intro t j z s
    by_contra ne
    exact n t j z ⟨s.mark,ne⟩ s
  obtain ⟨α₁,i,h,g⟩ := d.last_at cL t.1 v
  have lt : α₁ < β₁ := i.2.lt_of_ne fun b' => o.2 (u.unique d (b' ▸ h))
  refine ⟨α₁,β₁,y,i.1,t.2,o.2,⟨h,u,lt,?_⟩,m⟩
  intro s j z b' q
  have l : DiskHit M D L s z := ⟨h.ordered u (Ioo_subset_Icc_self j),b',q⟩
  have y' := m s ⟨i.1.trans j.1.le,j.2⟩ z l
  exact g s ⟨j.1,j.2.le⟩ (y' ▸ l)

public theorem mark_of_quiet (k : M.Finite) (v : DiskHit M D L α a)
    (w : DiskHit M D L β b) (r : α ≤ β) (q : gapsWithin f p cL α β = ∅) :
    b = a := by
  by_contra e
  obtain ⟨u,t,y,l,h,n,g,-⟩ := (f.layer.mono p).change_gap k cL v w r e
  have m : (u,t) ∈ gapsWithin f p cL α β :=
    ⟨g.active (g.of_ne cL f p n.symm),l,h⟩
  rwa [q] at m

/-- Even a contact in the middle of a connector has the same mark. -/
public theorem Connector.mark (d : Connector f p cL α β a)
    (k : M.Finite) (h : α₁ ∈ Icc α β) (t : DiskHit M D L α₁ b) : b = a :=
  mark_of_quiet k d.left t h.1
    (eq_empty_of_subset_empty ((gapsWithin_subset le_rfl h.2).trans d.quiet.subset))

/-- Between the chosen contacts every subinterval with contact
endpoints is itself a connector. -/
public theorem Connector.part (d : Connector f p cL α β a)
    (i : α ≤ α₁) (j : β₁ ≤ β) (h : α₁ ≤ β₁)
    (v : DiskHit M D L α₁ a) (w : DiskHit M D L β₁ a) :
    Connector f p cL α₁ β₁ a :=
  ⟨v,w,h,eq_empty_of_subset_empty ((gapsWithin_subset i j).trans d.quiet.subset)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
