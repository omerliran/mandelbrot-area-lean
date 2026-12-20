module

public import MandelbrotArea.SurgeryRootFloorBoundedDrops
public import MandelbrotArea.RimReturnExteriorFrequency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Counting spatial drops with unbounded terminal derivatives
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open ExteriorLift.Free

/-- A single threshold function for drops. The terminal derivatives
can be unbounded along the selected sequence. -/
public theorem drop_scale :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 2 ≤ Φ t) ∧
    ∃ Λ : ℝ → ℝ, Depth Λ ∧ ∀ {c y : ℂ} {n : ℕ}, c ∉ attracting →
      y ∈ zeros c n →
      (∀ z ∈ zeros c (n-1), Φ ‖dyn c (n+1)‖*dist y c ≤ dist z c) →
      Contacts.Deep c n (Λ ‖dyn c (n+1)‖) := by
  obtain ⟨A,a,F⟩ := drop_return
  obtain ⟨Λ,l⟩ := ExteriorLift.Free.depth
  let Φ (t : ℝ) := max 2 (A*(Λ t)^2*(max 1 t)^2)
  have p : 0 < A := one_pos.trans a
  have t (x) : 1 ≤ Λ x := by linarith only [l.lower x]
  have q (x : ℝ) : 1 ≤ max 1 x := le_max_left _ _
  have U : Monotone Φ := by
    intro u v h
    have g := zero_le_one.trans (t u)
    have b := zero_le_one.trans (q u)
    apply max_le_max le_rfl
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g (l.mono h) 2) p.le)
      (pow_le_pow_left₀ b (max_le_max le_rfl h) 2) (sq_nonneg _) (by positivity)
  refine ⟨Φ,U,fun _ ↦ le_max_left _ _,Λ,l,?_⟩
  intro c y n s Y G
  let E := ‖dyn c (n+1)‖
  have W := (F s (t E) (q E) (le_max_right _ _) Y (fun i v z Z ↦
    (mul_le_mul_of_nonneg_right (le_max_right 2 _) dist_nonneg).trans
      (G _ ⟨i,by omega,Z⟩))).2.2
  exact Powers.weaker W (le_mul_of_one_le_right (zero_le_one.trans (t E))
    (Real.one_le_sqrt.mpr (q E)))

public theorem drop_count :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ t, 2 ≤ Φ t) ∧
    ∀ {c : ℂ} {K : ℝ}, c ∉ attracting → 0 < K →
      (∀ᶠ N : ℕ in atTop, ∃ I : Finset ℕ, I.card = N ∧
        ∀ n ∈ I, 0 < n ∧ ‖dyn c (n+1)‖^2 ≤ K*N ∧
        ∃ y ∈ zeros c n, ∀ z ∈ zeros c (n-1), Φ ‖dyn c (n+1)‖*dist y c ≤ dist z c) →
      Ample c := by
  obtain ⟨Φ,h,u,Λ,H,G⟩ := drop_scale
  refine ⟨Φ,h,u,?_⟩
  intro c K s p q
  apply H.frequency s p
  filter_upwards [q] with N e
  obtain ⟨I,a,g⟩ := e
  refine ⟨I,a,?_⟩
  intro n l
  obtain ⟨b,d,y,Y,D⟩ := g n l
  exact ⟨b,d,G s Y D⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
