module

public import MandelbrotArea.SurgeryRootFloorOccupation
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
# Bounds for visit moments using only precritical roots
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open Rescaling.Span

variable {N : ℕ} {I : Finset ℕ} {t ξ α K : ℝ}

/-- For a fixed comparison coefficient A, selecting the first
precritical root gives a block of samples after every small visit. -/
@[expose] public def Sampling (A : ℝ) :=
  scaleCost ≤ A ∧ ∀ {c : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → ‖critical n c‖ ≤ r →
      ∃ m ≤ n, Sample c m r ∧ ∃ z, (quad c)^[m] z = 0 ∧ dist z c ≤ A*r^2

/-- Only actual zeros in the dynamical plane enter this test. -/
@[expose] public def RootBound (A : ℝ) (c : ℂ) (n : ℕ) (B ξ : ℝ) :=
  ∀ i < n, ∀ t : ℝ, 0 ≤ t → ∀ z, (quad c)^[i] z = 0 →
    dist z c ≤ A*(Real.exp t*‖critical n c‖)^2 →
    weights c n ≤ B*Real.exp (ξ*t)*weights c i

public lemma RootBound.mass (h : RootBound A c n B ξ) (a₀ : Sampling A) (s : c ∉ attracting) (e : 0 < B)
    (v : 0 ≤ t) (a : ∀ i ∈ I, i < n ∧ stretch c n i ≤ t) :
    (∑ i ∈ I, ‖dyn c (i+1)‖⁻¹) ≤ 2*B*Real.exp (ξ*t) := by
  have p := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have u := mul_pos (Real.exp_pos t) p
  have b : ‖critical n c‖ ≤ Real.exp t*‖critical n c‖ :=
    le_mul_of_one_le_left p.le (Real.one_le_exp_iff.mpr v)
  have J (i) (l : i ∈ I) : i < n ∧ ‖critical i c‖ ≤ Real.exp t*‖critical n c‖ := by
    obtain ⟨d,g⟩ := a _ l
    rw [← Real.exp_le_exp,Prefix.stretch,Real.exp_log (div_pos
      (norm_pos_iff.mpr (LocalSize.no_zero s i)) p),div_le_iff₀ p] at g
    exact ⟨d,g⟩
  rcases I.eq_empty_or_nonempty with rfl|⟨i,l⟩
  · rw [Finset.sum_empty]
    positivity
  obtain ⟨m,_,H,z,Z,M⟩ := a₀.2 s u b
  have y := H.gap (J i l).2 b (J i l).1
  apply le_of_mul_le_mul_right _ (weights_pos c m)
  linarith only [H.occupation s b J,h m (by omega) t v z Z M]

public theorem RootBound.moment (h : RootBound A c n B ξ) (a₀ : Sampling A) (s : c ∉ attracting)
    (d : Contacts.Deep c n 1) (e : 0 < B) (v : 0 ≤ ξ) (w : ξ < α) :
    (∑ i ∈ Finset.range n, Real.exp (-α*stretch c n i)*‖dyn c (i+1)‖⁻¹) ≤
      2*B*Real.exp ξ/(1-Real.exp (-(α-ξ))) := by
  let f := fun i ↦ Real.exp (-ξ*stretch c n i)*‖dyn c (i+1)‖⁻¹
  by_contra! t
  have m : 2*B*Real.exp ξ/(1-Real.exp (-(α-ξ))) <
      ∑ i ∈ Finset.range n, Real.exp (-(α-ξ)*stretch c n i)*f i := by
    refine lt_of_lt_of_eq t (Finset.sum_congr rfl ?_)
    intro i _
    unfold f
    rw [← mul_assoc,← Real.exp_add,show -(α-ξ)*stretch c n i + -ξ*stretch c n i =
      -α*stretch c n i by ring]
  obtain ⟨x,o,I,y,u,r⟩ := VariableDisk.slice (sub_pos.mpr w) (by positivity) (stretch c n) f
    (fun _ l ↦ ⟨VariableDisk.nonnegative s d (Finset.mem_range.mp l),by unfold f; positivity⟩) m
  apply r.not_ge
  have g := h.mass a₀ s e (show 0 ≤ x+1 by positivity)
    (fun i l ↦ ⟨Finset.mem_range.mp (y l),(u i l).2.le⟩)
  have a := mul_le_mul_of_nonneg_left g (Real.exp_pos (-ξ*x)).le
  rw [Finset.mul_sum,mul_left_comm,← Real.exp_add,show -ξ*x+ξ*(x+1) = ξ by ring] at a
  refine le_trans ?_ a
  apply Finset.sum_le_sum
  intro i l
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (u i l).1 (neg_nonpos.mpr v))) (by positivity)

public theorem RootBound.high (h : RootBound A c n B ξ) (a₀ : Sampling A) (s : c ∉ attracting)
    (d : Contacts.Deep c n 1) (e : 0 < B) (v : 0 ≤ ξ) (w : ξ < (N:ℝ)) :
    High.energy c n N ≤ 2*B*Real.exp ξ/(1-Real.exp (-((N:ℝ)-ξ))) := by
  refine le_trans (le_of_eq ?_) (h.moment a₀ s d e v w)
  unfold High.energy
  apply Finset.sum_congr rfl
  intro i _
  rw [High.atom,Prefix.stretch,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log
    (div_pos (norm_pos_iff.mpr (LocalSize.no_zero s i)) (norm_pos_iff.mpr (LocalSize.no_zero s n))),
    ← inv_pow,inv_div,div_eq_mul_inv]

end
end MandelbrotArea.Periods.Surgery.RootFloor
