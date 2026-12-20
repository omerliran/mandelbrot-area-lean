module

public import MandelbrotArea.SurgeryRootFloorTerminalDrop
public import MandelbrotArea.SurgeryRootFloorBoundedDrops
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
# Coverage by relative drops over intervals of arbitrary length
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

open Renorm.Expansion Renorm.Julia Renorm.Contraction
variable {u v b t : ℝ} {h q l : ℕ}

/-- An arbitrarily long window with a drop faster than the
separation rate suffices. The terminal root may be any root of
its depth. -/
public theorem window_component (k : 1 ≤ K) :
    ∃ T D : ℝ, 2 ≤ T ∧ 0 < D ∧ ∀ {c y : ℂ} {m n : ℕ}, c ∈ exceptional →
      2 ≤ m → m ≤ n → ‖dyn c (n+1)‖ ≤ K → (quad c)^[n] y = 0 →
      (∀ z ∈ zeros c (m-1), T*4^(n-m)*dist y c ≤ dist z c) →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨C,b,F⟩ := terminal_drop
  obtain ⟨T,D,t,d,G⟩ := bounded_component k
  refine ⟨C*T,D,t.trans (le_mul_of_one_le_left (by linarith only [t]) b),d,?_⟩
  intro c y m n s u l v Y f
  apply G s.2 (by omega) v ⟨n,le_rfl,Y⟩
  exact F s u l (by linarith only [t]) Y (fun z Z ↦ by
    rw [mul_right_comm C];exact f _ Z)

public theorem window_coverage (k : 1 ≤ K) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ {c : ℂ}, c ∈ exceptional →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ K ∧ ∃ m : ℕ, 2 ≤ m ∧ m ≤ n ∧
        ∃ y, (quad c)^[n] y = 0 ∧
          ∀ z ∈ zeros c (m-1), T*4^(n-m)*dist y c ≤ dist z c) → Ample c := by
  obtain ⟨T,D,t,d,G⟩ := window_component k
  refine ⟨T,t,?_⟩
  intro c s h
  apply VariableDisk.repeated d
  apply h.mono
  rintro n ⟨v,m,u,l,y,Y,f⟩
  exact G s u l v Y f

end
end MandelbrotArea.Periods.Surgery.RootFloor
