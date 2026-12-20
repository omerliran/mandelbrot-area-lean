module

public import MandelbrotArea.SurgeryRootFloorConnectedPull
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
# An end estimate in a period interval with no controlled component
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

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

/-- No component up to the requested score in the period interval
(t,n+1]. -/
@[expose] public def MissesScore (c : ℂ) (t n : ℕ) (D : ℝ) :=
  ∀ U : ↑components, t < period U → period U ≤ n+1 → D < score c U

public lemma MissesScore.trim (h : MissesScore c t n D) (k : i ≤ n) (b : B ≤ D) :
    MissesScore c t i B := fun U a u ↦ b.trans_lt (h U a (by omega))

/-- The earlier forward estimate supplies a lower radius and an
upper derivative at the end when no component has yet been found. -/
public lemma end_floor (b : ℕ) (a : 1 ≤ K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting →
      0 < r → n+1 ≤ b*t → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      ‖dyn c (n+1)‖ ≤ K → MissesScore c t n D →
      r/C ≤ ‖critical n c‖ ∧ r*‖dyn c n‖ ≤ C*K := by
  obtain ⟨C,D,u,v,Y⟩ := forward_fraction b a
  refine ⟨C,D,u,v,?_⟩
  intro c n t r s p I H k W
  have o := zero_lt_one.trans_le u
  have m : r ≤ C*‖critical n c‖ := by
    by_contra! e
    obtain ⟨U,f,h,g⟩ := Y s I k (fun i l ↦ by linarith only [p,e,H i l])
    exact (W U f h).not_ge g
  refine ⟨(div_le_iff₀' o).mpr m,?_⟩
  rw [critical_step] at k
  linarith only [mul_le_mul_of_nonneg_left k o.le,
    mul_le_mul_of_nonneg_right m (norm_nonneg (dyn c n)),mul_nonneg p.le (norm_nonneg (dyn c n))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
