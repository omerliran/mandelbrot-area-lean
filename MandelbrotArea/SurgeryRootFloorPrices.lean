module

public import MandelbrotArea.SurgeryRootFloorEndpoint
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
# Paying for each perturbation with a running bound on inverse derivatives
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

variable {b : ℕ → ℝ}

/-- The i-th inverse cost may be any bound for all reciprocal
derivatives through depth i, evaluated only at c. -/
@[expose] public def Prices (c : ℂ) (n : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ i, 1 ≤ b i*‖dyn c j‖

public lemma Prices.one (h : Prices c n b) (l : i ≤ n) : 1 ≤ b i := by
  simpa only [show dyn c 0 = 1 from rfl,norm_one,mul_one] using h i l 0 (Nat.zero_le _)

public lemma Prices.mono (h : Prices c n b) (l : i ≤ n) : Prices c i b :=
  fun k t ↦ h k (t.trans l)

public lemma Prices.sum (h : Prices c n b) (l : i ≤ n) :
    ∑ j ∈ Finset.range (i+1), b j ≤ ∑ j ∈ Finset.range (n+1), b j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ l))
  exact fun _ m _ ↦ zero_le_one.trans (h.one (Nat.le_of_lt_succ (Finset.mem_range.mp m)))

public lemma Prices.pos (h : Prices c n b) :
    0 < ∑ j ∈ Finset.range (n+1), b j := by
  have a := h.sum (Nat.zero_le _)
  rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at a
  exact one_pos.trans_le ((h.one (Nat.zero_le _)).trans a)

/-- An orbit at a different parameter can be reached in the original
plane while all lower orders are free of roots on the larger disk. -/
public theorem transport :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c a : ℂ} {n : ℕ} {r : ℝ} {b : ℕ → ℝ},
      c ∉ attracting → Clear c n r → Prices c n b →
      A*(∑ i ∈ Finset.range (n+1), b i)*dist c a < r^2 →
      ∃ w, (quad c)^[n] w = critical n a ∧
        dist w c ≤ A*(∑ i ∈ Finset.range (n+1), b i)*dist c a := by
  obtain ⟨C,t,G⟩ := bound
  refine ⟨2*C,by linarith only [t],?_⟩
  intro c a n r b s H h v
  have z : 1 ≤ 2*C := by linarith only [t]
  rw [Finset.mul_sum] at v ⊢
  refine orbit_endpoint (b:=fun i ↦ 2*C*b i) ?_
    (one_le_mul_of_one_le_of_one_le z (h.one (Nat.zero_le _))) v
  intro i l
  have p := one_pos.trans_le (h.one l)
  refine ⟨mul_pos (one_pos.trans_le z) p,?_⟩
  intro u q
  have D : Clear c i r := ⟨H.pos,fun j m ↦ H.free j (m.trans_le l)⟩
  obtain ⟨j,m,W⟩ := G s D (mem_ball.mp q).le
  linarith only [h i l j m,mul_le_mul_of_nonneg_left W p.le]

end
end MandelbrotArea.Periods.Surgery.RootFloor
