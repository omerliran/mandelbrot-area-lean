module

public import MandelbrotArea.RimWitnessMain
public import MandelbrotArea.ReturnWidthStage
public import MandelbrotArea.UniformizeLift
public import MandelbrotArea.FiniteExteriorAgree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Constructing the physical lift on an actual open segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {n l u : ℕ} {A : Set ℂ}
  {s : ℝ} {f g : ℂ → ℂ} {w : ℂ} {Z : Side S}
  {X' Y' : Side S}
  {v : I → ℂ} {t t₀ t₁ : I}
  {B : Layout (Fin (m+1))} {ψ φ : ℂ → ℂ} {T : ℕ → ℂ → ℂ} {b₀ : Sizes} {k₀ : ℕ}

/-- A given lift through a pushed iterate also solves the physical
polynomial equation wherever the two maps agree over the exterior. -/
public theorem PhysicalSheet.change (h : PhysicalSheet S Q G)
    (u : EqOn Q R (Q ⁻¹' S.region)) : PhysicalSheet S R G := by
  refine ⟨h.cont,fun z a => ?_⟩
  have l : G z ∈ Q ⁻¹' S.region := by
    rw [mem_preimage,h.over _ a]
    exact S.cover.into a
  exact (u l).symm.trans (h.over z a)

/-- A disk point on the projection above the value at an interior time. -/
public theorem Layout.over_time (S : Layout Idx) (q : MapsTo (Q ∘ η) (Ioo 0 1) S.region)
    (p : t ∈ Ioo (0:I) 1) : ∃ z ∈ disk, S.proj z = Q (η t) := by
  have a := q p
  rw [← S.cover.onto] at a
  exact a

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
