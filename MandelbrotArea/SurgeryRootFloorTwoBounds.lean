module

public import MandelbrotArea.SurgeryRootFloorVariation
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
# Separate bounds using the absolute sum and the largest complex partial sum
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {S T : ℝ} {b : ℕ → ℝ}

/-- Individual inverse steps are bounded by the largest partial sum.
Their accumulated costs are bounded by the sum of the absolute values. -/
public theorem two_bounds :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {n : ℕ} {r S : ℝ}, c ∉ attracting →
      Clear c n r → (∀ i ≤ n, ‖partialSum c (i+1)‖ ≤ S) →
      ∃ b : ℕ → ℝ, (∑ i ∈ Finset.range (n+1), b i) ≤ K*weights c n ∧
      ∀ i ≤ n, 0 < b i ∧ ∀ x ∈ ball c (r^2/2),
        deriv ((quad c)^[i]) x ≠ 0 ∧ ‖(deriv ((quad c)^[i]) x)⁻¹‖ < K*S ∧
        ‖(deriv ((quad c)^[i]) x)⁻¹‖ < b i := by
  obtain ⟨A,t,H⟩ := simultaneous
  obtain ⟨C,v,G⟩ := bound
  refine ⟨A+2*C,by linarith only [t,v],?_⟩
  intro c n r S s D m
  have o : 1 ≤ S := by simpa [partialSum,dyn,orbit] using m 0 (Nat.zero_le _)
  obtain ⟨b,_,V,J⟩ := H s D
  refine ⟨b,J.trans (mul_le_mul_of_nonneg_right (by linarith only [v]) (weights_pos _ _).le),?_⟩
  intro i l
  obtain ⟨p,P⟩ := V i l
  refine ⟨p,?_⟩
  intro x X
  have B := P x X
  have U := pos_of_mul_pos_right (one_pos.trans B) p.le
  refine ⟨norm_pos_iff.mp U,?_,by rw [norm_inv,← one_div,div_lt_iff₀ U];exact B⟩
  have L : Clear c i r := ⟨D.pos,fun j z ↦ D.free _ (z.trans_le l)⟩
  obtain ⟨j,J₁,N⟩ := G s L ((mem_ball.mp X).le.trans (half_le_self (sq_nonneg r)))
  have q : NoShort c j := fun _ _ z ↦ s (mem_iUnion.mpr ⟨_,z⟩)
  have Y := norm_pos_iff.mpr q.nonzero
  have Z := partial_piece m (J₁.trans l)
  rw [norm_inv,← one_div,div_le_iff₀ Y] at Z
  rw [norm_inv,← one_div,div_lt_iff₀ U]
  linarith only [Z,mul_le_mul_of_nonneg_left N (show 0 ≤ 2*S by linarith only [o]),
    mul_pos (mul_pos (one_pos.trans_le t) (one_pos.trans_le o)) U]

end
end MandelbrotArea.Periods.Surgery.RootFloor
