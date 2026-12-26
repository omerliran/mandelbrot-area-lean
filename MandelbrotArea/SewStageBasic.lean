module

public import MandelbrotArea.SewTrimMain
public import MandelbrotArea.MarkedJoinShorten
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
# Disjointness and endpoint relations on recorded gaps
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
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}

public theorem DiskHit.promote (h : DiskHit K D L α a) (i : K ⊆ M) :
    DiskHit M D L α a := ⟨h.time,i h.mark,h.point⟩

public theorem Same.not_peripheral (h : Same M γ η)
    (e : ¬ Peripheral M γ) : ¬ Peripheral M η := by
  intro w
  apply e
  intro U v
  obtain ⟨ξ,j,t⟩ := w U (h.zero.symm ▸ v)
  exact ⟨ξ,h.trans j,t⟩

public theorem DiskGap.disjoint_of_left_ne (g : DiskGap K D L α β a b)
    (h : DiskGap K D L α₁ β₁ y z) (d : DiskLayer K D) (ne : a ≠ y) :
    Disjoint (Ioo α β) (Ioo α₁ β₁) := by
  rw [disjoint_left]
  intro s u w
  rcases g.compare d h with l | r | t
  · exact (not_lt_of_ge l) (w.1.trans u.2)
  · exact (not_lt_of_ge r) (u.1.trans w.2)
  exact ne t.2.2.1

/-- The directed edges actually recorded in this word. -/
@[expose] public def wordEdge (ω : List C(I,ℂ)) (a b : ℂ) : Prop :=
  ∃ γ ∈ ω, γ 0 = a ∧ γ 1 = b

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
