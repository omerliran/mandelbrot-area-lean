module

public import MandelbrotArea.WideBandResult
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Relative neighborhoods over a physical boundary point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

/-- The height-one strip with both horizontal boundary lines. -/
@[expose] public def fullBand := {z : ℂ | z.im ∈ Icc (0:ℝ) 1}

public theorem full_cases (m : z ∈ fullBand) : z ∈ band 1 ∨ z ∈ axis ∨ z.im = 1 := by
  rcases lt_or_eq_of_le m.1 with a|a
  · rcases lt_or_eq_of_le m.2 with b|b
    · exact .inl ⟨a,b⟩
    · exact .inr (.inr b)
  exact .inr (.inl a.symm)

public theorem unfold_nonneg (m : z ∈ fullBand) : 0 ≤ (unfoldLevel z).im := by
  rcases full_cases m with a|a|a
  · exact (unfold_up a).le
  · obtain ⟨_,_,r⟩ := unfold_real a
    rw [r,Complex.ofReal_im]
  · obtain ⟨_,_,r⟩ := unfold_lid a
    rw [r,Complex.ofReal_im]

public theorem Side.back_full (X : Side S) (a : z ∈ fullBand) : X.place (X.lift z) = z :=
  X.orient.reverse_level (full_cases a)

public theorem Side.front (X : Side S) (a : z ∈ fullBand) :
    X.coord (X.lift z) = unfoldLevel z := X.orient.back (unfold_nonneg a)

public theorem Side.lift_reg (X : Side S) (a : z ∈ fullBand) :
    AnalyticAt ℂ X.lift z := (X.orient.source_reg (unfold_nonneg a)).comp (unfold_regular z)

/-- Whether right up to an end or in the interior, images of all
source neighborhoods contain relative neighborhoods on the physical side. -/
public structure Reached (U : Set ℂ) (f : ℂ → ℂ) (B : Set ℂ) (z : ℂ) : Prop where
  limit : f z ∈ closure U
  covers : ∀ N ∈ 𝓝 z, f '' (N ∩ B) ∈ 𝓝[U] (f z)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
