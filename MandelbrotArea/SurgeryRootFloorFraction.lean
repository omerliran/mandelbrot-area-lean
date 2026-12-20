module

public import MandelbrotArea.SurgeryRootFloorLinkedVisit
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
# A test on any prescribed initial fraction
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

variable {b t : ℕ}

/-- Inspect only preimages of depth strictly below t. If they miss
a fixed multiple of the squared terminal scale, a component is
forced in the remaining period interval, up to any fixed multiple
of t. -/
public theorem fraction (b : ℕ) (k : 1 ≤ K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → ‖dyn c (n+1)‖ ≤ K →
      (∀ j < t, ∀ z, (quad c)^[j] z = 0 → C*‖critical n c‖^2 < dist z c) →
      ∃ H : ↑components, t < period H ∧ period H ≤ n+1 ∧ score c H ≤ D := by
  induction b generalizing K with
  | zero =>
    exact ⟨1,1,le_rfl,one_pos,fun _ e ↦ by simp at e⟩
  | succ b ih =>
    obtain ⟨T,D,q,d,H⟩ := predecessor k
    have a : 1 ≤ (27/4)*T*K := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) q) k
    obtain ⟨V,W,v,w,G⟩ := ih a
    let L := max V (9*scaleCost)
    have h : 1 ≤ L := v.trans (le_max_left ..)
    have y : scaleCost ≤ L := (show scaleCost ≤ 9*scaleCost by
      linarith only [Span.scale_one]).trans (le_max_right ..)
    have u : 1 ≤ T^2 := one_le_pow₀ q
    refine ⟨L*T^2,max D W,one_le_mul_of_one_le_of_one_le h u,
      d.trans_le (le_max_left ..),?_⟩
    intro c n t s e E F
    have r : t < n+1 := by
      by_contra! bad
      obtain ⟨z,⟨j,m,Z⟩,o⟩ := first_root s n
      exact (F j (by omega) z Z).not_ge (o.trans (mul_le_mul_of_nonneg_right
        (y.trans (le_mul_of_one_le_right (zero_le_one.trans h) u)) (sq_nonneg _)))
    have t₀ : 0 < t := Nat.pos_of_mul_pos_left ((Nat.succ_pos _).trans_le e)
    rcases H s (show 0 < n by omega) E with ⟨U,g,f⟩|⟨i,l,X,_,Y⟩
    · exact ⟨U,by omega,g.le,f.trans (le_max_left ..)⟩
    have B : t < n-i := by
      by_contra! bad
      obtain ⟨z,⟨j,m,Z⟩,o⟩ := between_visits s l X (le_mul_of_one_le_left (norm_nonneg _) q)
      rw [mul_pow,← mul_assoc] at o
      exact (F j (by omega) z Z).not_ge (o.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) (sq_nonneg _)))
    rw [Nat.succ_mul] at e
    have g (j) (J : j < t) (z) (Z : (quad c)^[j] z = 0) :
        V*‖critical i c‖^2 < dist z c := by
      have b₁ := pow_le_pow_left₀ (norm_nonneg _) X 2
      rw [mul_pow] at b₁
      apply lt_of_le_of_lt _ (F _ J z Z)
      rw [mul_assoc]
      exact mul_le_mul (le_max_left ..) b₁ (sq_nonneg _) (zero_le_one.trans h)
    obtain ⟨U,b₁,b₂,b₃⟩ := G s (by omega : i+1 ≤ b*t) Y g
    exact ⟨U,b₁,by omega,b₃.trans (le_max_right ..)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
