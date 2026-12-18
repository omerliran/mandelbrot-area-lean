module

public import MandelbrotArea.SurgeryShiftBridgeApply
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# From complementary derivative bounds to a bounded return multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

@[expose] public def Flat (c : ℂ) (i j : ℕ) (A : ℝ) :=
  ∀ l ≤ j, ‖deriv ((quad c)^[j]) (critical (i+1) c)‖ ≤ A * ‖dyn c l‖

public lemma low_flat (v : Low c A (i+1+j)) (b : 0 < ε) (h : ε ≤ ‖dyn c (i+1)‖) :
    Flat c i j (A/ε) := by
  intro l t
  have f := v l (by omega)
  rw [add_comm (i+1),dyn_add,norm_mul] at f
  rw [div_mul_eq_mul_div,le_div_iff₀ b]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans f

public theorem slope (p : 0 < δ) (b : 1 ≤ B) (t : 1 ≤ T) (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ}
      {W : ℂ → ℂ}, ReturnAt c a R δ B i j n W → Moving c W i T → Flat c i j A →
      ‖mulAt c (W c) (j+1)‖ ≤ 2*‖W c‖*C := by
  obtain ⟨C,α,k,_,h⟩ := apply_bridge p b t A
  refine ⟨C,k,?_⟩
  intro c a R i j n W u v f
  obtain ⟨l,m,w⟩ := (Finset.range (j+1)).exists_min_image (fun l ↦ ‖dyn c l‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have y := Nat.le_of_lt_succ (Finset.mem_range.mp m)
  have r := norm_pos_iff.mpr (no_short_of_out u.outside l).nonzero
  have z := h u v r (fun _ l ↦ w _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l))) (f l y)
  have g : ‖dyn c l‖ ≤ 1 := by
    simpa only [show dyn c 0 = 1 from rfl,norm_one] using w 0 (Finset.mem_range.mpr (Nat.succ_pos _))
  rw [derivative_start]
  exact mul_le_mul_of_nonneg_left (z.1.trans (mul_le_of_le_one_right (zero_le_one.trans k) g))
    (by positivity)

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
