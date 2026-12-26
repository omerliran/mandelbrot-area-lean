module

public import MandelbrotArea.DiskShortCollar
public import MandelbrotArea.DiskShortContained
public import MandelbrotArea.DiskShortShrink
public import MandelbrotArea.DiskShortUniform
public import MandelbrotArea.DiskShortFinite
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
# Finiteness of significant gaps of any continuous leaf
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

/-- The open intervals kept in the ordered physical word. -/
@[expose] public def activeGaps (f : DiskFrames N D χ) (p : M ⊆ N)
    (c : ContinuousOn L (Icc 0 1)) : Set (ℝ × ℝ) :=
  {u | ∃ a b, ∃ g : DiskGap M D L u.1 u.2 a b, g.essential c f p}

/-- The cutoff is allowed to depend on the leaf, disks and mark set.
It is independent of the number and arrangement of the contacts. -/
public theorem DiskFrames.cutoff (f : DiskFrames N D χ) (p : M ⊆ N)
    (k : M.Finite) (c : ContinuousOn L (Icc 0 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ activeGaps f p c, ε ≤ u.2-u.1 := by
  have d := f.layer.mono p
  have near : ∀ᶠ ε : ℝ in 𝓝 0, ∀ a ∈ M, ∀ α β b, ∀ g : DiskGap M D L α β a b,
      g.essential c f p → ε ≤ β-α := by
    refine (k.eventually_all).mpr ?_
    intro a v
    obtain ⟨U,C,u⟩ := d.collar k v
    obtain ⟨ζ,q,r⟩ := u.short (d.pointed a v).compact c
    filter_upwards [eventually_lt_nhds q] with ε e α β b g w
    apply le_of_not_gt
    intro short
    have t := r α β g.left.time.1 g.lt.le g.right.time.2 g.left.point (short.trans e)
    exact w (u.chart.peripheral (g.horizontal c f p) (g.in_collar c f p u t).2)
  have pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,u,v⟩ := (pos.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,u,?_⟩
  rintro _ ⟨a,b,g,e⟩
  exact v a g.left.mark _ _ b g e

/-- The set of significant gaps is finite for any continuous leaf.
There is no finiteness requirement on the other gaps. -/
public theorem DiskFrames.active_finite (f : DiskFrames N D χ) (p : M ⊆ N)
    (k : M.Finite) (c : ContinuousOn L (Icc 0 1)) : (activeGaps f p c).Finite := by
  obtain ⟨ε,e,t⟩ := f.cutoff p k c
  refine finite_separated_gaps e ?_ ?_
  · intro u v
    have r := t u v
    obtain ⟨a,b,g,_⟩ := v
    exact ⟨g.left.time.1,g.right.time.2,r⟩
  rintro z ⟨_,_,g,_⟩ w ⟨_,_,h,_⟩ ne
  rcases g.compare (f.layer.mono p) h with l | r | ⟨x,y,-⟩
  · exact .inl l
  · exact .inr r
  exact (ne (Prod.ext x y)).elim

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
