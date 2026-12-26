module

public import MandelbrotArea.DiskCapMain
public import MandelbrotArea.StripTraceInterior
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
# Consecutive physical contacts and the original closed segment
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

/-- A contact of a physical leaf with a disk, recording its mark. -/
public structure DiskHit (M : Set ℂ) (D : ℂ → Set ℂ) (L : ℝ → ℂ)
    (α : ℝ) (a : ℂ) : Prop where
  time : α ∈ Icc (0:ℝ) 1
  mark : a ∈ M
  point : L α ∈ D a

/-- Consecutive contacts at a specified level. There is no assumption
on the total number of contacts, or on their transversality. -/
public structure DiskGap (M : Set ℂ) (D : ℂ → Set ℂ) (L : ℝ → ℂ)
    (α β : ℝ) (a b : ℂ) : Prop where
  left : DiskHit M D L α a
  right : DiskHit M D L β b
  lt : α < β
  clear : ∀ s ∈ Ioo α β, ∀ w ∈ M, L s ∉ D w

public theorem leafTime_zero (α β : ℝ) : leafTime α β 0 = α := by simp [leafTime]

public theorem leafTime_one (α β : ℝ) : leafTime α β 1 = β := by
  change α + (β - α) * 1 = β
  ring

public theorem leafTime_closed (p : α ≤ β) (t : I) :
    leafTime α β t ∈ Icc α β := by
  have w := sub_nonneg.mpr p
  refine ⟨le_add_of_nonneg_right (mul_nonneg w t.property.1),?_⟩
  unfold leafTime
  linarith only [mul_le_of_le_one_right w t.property.2]

/-- The original closed segment, including the constant segment
when the two times agree. -/
@[expose] public def leafArc (c : ContinuousOn L (Icc 0 1))
    (l : 0 ≤ α) (p : α ≤ β) (r : β ≤ 1) : C(I,ℂ) :=
  ⟨fun t => L (leafTime α β t), c.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtype_val))
    (fun t => Icc_subset_Icc l r (leafTime_closed p t))⟩

@[expose] public def DiskGap.arc (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) : C(I,ℂ) :=
  leafArc c g.left.time.1 g.lt.le g.right.time.2

public theorem DiskGap.arc_zero (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) : g.arc c 0 = L α :=
  congrArg L (leafTime_zero α β)

public theorem DiskGap.arc_one (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) : g.arc c 1 = L β :=
  congrArg L (leafTime_one α β)

public theorem DiskGap.away (g : DiskGap M D L α β a b)
    (c : ContinuousOn L (Icc 0 1)) (w : t ∈ Ioo (0:I) 1) (y : z ∈ M) :
    g.arc c t ∉ D z := by
  have p := leafTime_in g.lt.ne w
  rw [min_eq_left g.lt.le,max_eq_right g.lt.le] at p
  exact g.clear _ p z y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
