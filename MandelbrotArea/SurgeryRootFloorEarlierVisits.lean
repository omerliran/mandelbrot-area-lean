module

public import MandelbrotArea.SurgeryRootFloorLaterPredecessor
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
# Many earlier returns without a parameter gap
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

/-- Bounded terminal derivative suffices. Every count and both
comparison constants are uniform in the base parameter. The
threshold time may depend on the parameter and the omitted prefix. -/
public theorem earlier_visits (m : ℕ) (k : 1 ≤ K) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ}, c ∉ attracting → ¬ Ample c → ∀ t : ℕ,
      ∀ᶠ n : ℕ in atTop, ‖dyn c (n+1)‖ ≤ K →
        ∃ I : Finset ℕ, I.card = m ∧ ∀ i ∈ I, t ≤ i ∧ i < n ∧
          ‖critical i c‖ ≤ T*‖critical n c‖ ∧
          ‖dyn c i‖ ≤ (27/4)^m*‖dyn c n‖ := by
  induction m generalizing K with
  | zero =>
    exact ⟨1,le_rfl,fun _ _ _ ↦ Eventually.of_forall fun _ _ ↦ ⟨∅,rfl,by simp⟩⟩
  | succ m ih =>
    obtain ⟨T,a,H⟩ := later_predecessor k
    have q : 1 ≤ T := by linarith only [a]
    have p : 1 ≤ (27/4:ℝ) := by norm_num
    have w := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p q) k
    obtain ⟨U,b,F⟩ := ih w
    refine ⟨U*T,one_le_mul_of_one_le_of_one_le b q,?_⟩
    intro c s f t
    obtain ⟨N,y⟩ := eventually_atTop.mp (F s f t)
    filter_upwards [H s f (max t N)] with n h e
    obtain ⟨i,l,r,X,Y,Z⟩ := h e
    obtain ⟨I,u,g⟩ := y i ((le_max_right ..).trans l) Z
    have d : i ∉ I := fun z ↦ lt_irrefl _ (g i z).2.1
    refine ⟨insert i I,by rw [Finset.card_insert_of_notMem d,u],?_⟩
    intro j J
    rw [pow_succ,mul_assoc,mul_assoc]
    rcases Finset.mem_insert.mp J with rfl|v
    · exact ⟨(le_max_left ..).trans l,r,
        X.trans (le_mul_of_one_le_left (by positivity) b),
        Y.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ p))⟩
    obtain ⟨a₁,a₂,a₃,a₄⟩ := g j v
    exact ⟨a₁,a₂.trans r,a₃.trans (mul_le_mul_of_nonneg_left X (by positivity)),
      a₄.trans (mul_le_mul_of_nonneg_left Y (by positivity))⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
