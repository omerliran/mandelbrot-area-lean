module

public import MandelbrotArea.StripBudgetBasic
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

/-!
# The pointwise supremum over every strip witness
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H Q : ℂ → ℂ} {V : ℂ → ℝ} {F : Λ → ℂ → ℂ}
  {A D : Set ℂ} {J : Set ℝ} {a b s t k d : ℝ} {z y : ℂ}

/-- Realized inverse Jacobians at a physical point, with zero included. -/
@[expose] public def stripValues (F : Λ → ℂ → ℂ) (A : Set ℂ) (y : ℂ) : Set ℝ :=
  insert 0 {r | ∃ i z, z ∈ A ∧ F i z = y ∧ stripWeight (F i) z = r}

@[expose] public def stripSup (F : Λ → ℂ → ℂ) (A : Set ℂ) (y : ℂ) : ℝ :=
  sSup (stripValues F A y)

/-- Each test point can be charged on a possibly different domain. -/
@[expose] public def CoversStrip (F : Λ → ℂ → ℂ) (A D : Set ℂ) : Prop :=
  ∀ i z, z ∈ A → ∃ j w, w ∈ D ∧ F j w = F i z ∧
    stripWeight (F i) z ≤ stripWeight (F j) w

public theorem strip_zero (F : Λ → ℂ → ℂ) (A : Set ℂ) (y : ℂ) :
    0 ∈ stripValues F A y := mem_insert _ _

public theorem stripSup_nonneg (b : ∀ y, BddAbove (stripValues F A y)) (y : ℂ) :
    0 ≤ stripSup F A y := le_csSup (b _) (strip_zero _ _ _)

public theorem stripWeight_le_sup (b : ∀ y, BddAbove (stripValues F A y))
    (i : Λ) (m : z ∈ A) : stripWeight (F i) z ≤ stripSup F A (F i z) :=
  le_csSup (b _) (.inr ⟨i,z,m,rfl,rfl⟩)

public theorem stripSup_test (h : ∀ i, StripMap (F i)) (s : A ⊆ band 1)
    (b : ∀ y, BddAbove (stripValues F A y)) (i : Λ) :
    StripTest (F i) A (stripSup F A) := by
  refine ⟨(h i).reg.mono s,fun z m => ?_⟩
  have k := mul_le_mul_of_nonneg_right (stripWeight_le_sup b i m) (stripJac_nonneg (F i) z)
  rwa [(h i).cancel (s m),stripJac_in _ (s m)] at k

public theorem stripSup_high (h : t < stripSup F A y) (p : 0 ≤ t) :
    ∃ i z, z ∈ A ∧ F i z = y ∧ t < stripWeight (F i) z := by
  obtain ⟨r,v,g⟩ := exists_lt_of_lt_csSup (show (stripValues F A y).Nonempty from
    ⟨0,strip_zero _ _ _⟩) h
  rcases v with e|⟨i,z,m,f,w⟩
  · exact (p.not_gt (g.trans_eq e)).elim
  exact ⟨i,z,m,f,g.trans_eq w.symm⟩

public theorem CoversStrip.level (h : CoversStrip F A D) (p : 0 ≤ t) :
    {y | t < stripSup F A y} ⊆ ⋃ i, F i '' (D ∩ {z | t < stripWeight (F i) z}) := by
  intro y l
  obtain ⟨i,z,m,f,v⟩ := stripSup_high l p
  obtain ⟨j,w,n,g,b⟩ := h i z m
  exact mem_iUnion.mpr ⟨j,w,⟨n,v.trans_le b⟩,g.trans f⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
