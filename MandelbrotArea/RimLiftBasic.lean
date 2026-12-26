module

public import MandelbrotArea.SheetEndsMain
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
# Ends of a physical segment lifted only on the open interval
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

/-- A continuous physical segment with a lift on its open part.
There is no condition on the lift's chosen values at zero or one. -/
public structure RimLift (S : Layout Idx) (Q G : ℂ → ℂ) (η : C(I,ℂ)) (v : I → ℂ) :
    Prop where
  sheet : PhysicalSheet S Q G
  cont : ContinuousOn v (Ioo 0 1)
  inside : MapsTo v (Ioo 0 1) disk
  along : ∀ t ∈ Ioo (0:I) 1, η t = G (v t)

/-- The initial tail of the very same lift enters every low band. -/
@[expose] public def LowStart (X : Side S) (v : I → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ t : I, 0 < t ∧ MapsTo v (Ioo 0 t) (X.lowBand r)

/-- The terminal tail of the lift enters every low band. -/
@[expose] public def LowFinish (Y : Side S) (v : I → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ t : I, t < 1 ∧ MapsTo v (Ioo t 1) (Y.lowBand r)

public theorem RimLift.project (h : RimLift S Q G η v) (a : t ∈ Ioo (0:I) 1) :
    S.proj (v t) = Q (η t) := by
  rw [h.along t a,h.sheet.over _ (h.inside a)]

public theorem RimLift.off (h : RimLift S Q G η v) (a : t ∈ Ioo (0:I) 1) :
    η t ∉ Q ⁻¹' S.marks := by
  rw [h.along t a]
  exact h.sheet.avoids (h.inside a)

public theorem reverse_time (a : t ∈ Ioo (0:I) 1) :
    unitInterval.symm t ∈ Ioo (0:I) 1 := by
  have u := unitInterval.strictAnti_symm a.2
  have w := unitInterval.strictAnti_symm a.1
  rw [unitInterval.symm_one] at u
  rw [unitInterval.symm_zero] at w
  exact ⟨u,w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
