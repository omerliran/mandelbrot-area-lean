module

public import MandelbrotArea.SurgeryRootFloorShortPair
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
# Comparing only forward visits up to a fraction of the return time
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

/-- A single return separated from the initial block of critical
values gives a component with period beyond that block. No
backward-orbit, parameter, or successive-record hypothesis. -/
public theorem forward_fraction (b : ℕ) (k : 1 ≤ K) :
    ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → ‖dyn c (n+1)‖ ≤ K →
      (∀ j < t, C*‖critical n c‖ < ‖critical j c‖) →
      ∃ H : ↑components, t < period H ∧ period H ≤ n+1 ∧ score c H ≤ D := by
  induction b generalizing K with
  | zero =>
    exact ⟨1,1,le_rfl,one_pos,fun _ e ↦ by simp at e⟩
  | succ b ih =>
    obtain ⟨T,D,q,d,H⟩ := predecessor k
    have a : 1 ≤ (27/4)*T*K := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) q) k
    obtain ⟨V,W,v,w,G⟩ := ih a
    obtain ⟨U,o,J⟩ := short_pair (b+1) (Nat.succ_pos _) k q
    have h : 1 ≤ max U (V*T) := o.trans (le_max_left ..)
    refine ⟨max U (V*T),max D W,h,d.trans_le (le_max_left ..),?_⟩
    intro c n t s e E F
    have r : t < n+1 := by
      by_contra! bad
      exact (F n bad).not_ge (le_mul_of_one_le_left (norm_nonneg _) h)
    have t₀ : 0 < t := Nat.pos_of_mul_pos_left ((Nat.succ_pos _).trans_le e)
    rcases H s (show 0 < n by omega) E with ⟨Z,g,f⟩|⟨i,l,X,_,Y⟩
    · exact ⟨Z,by omega,g.le,f.trans (le_max_left ..)⟩
    have B : t < n-i := by
      by_contra! bad
      obtain ⟨j,m,z⟩ := J s l (by omega) bad E X
      exact (F j m).not_ge (z.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)))
    rw [Nat.succ_mul] at e
    have g (j) (y : j < t) : V*‖critical i c‖ < ‖critical j c‖ := by
      have z := mul_le_mul_of_nonneg_left X (show 0 ≤ V by positivity)
      rw [← mul_assoc] at z
      exact lt_of_le_of_lt (z.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (norm_nonneg _))) (F _ y)
    obtain ⟨Z,b₁,b₂,b₃⟩ := G s (by omega : i+1 ≤ b*t) Y g
    exact ⟨Z,b₁,by omega,b₃.trans (le_max_right ..)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
