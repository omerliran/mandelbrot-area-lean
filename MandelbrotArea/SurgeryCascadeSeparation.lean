module

public import MandelbrotArea.SurgeryCascadeInverse
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Two time intervals determine a derivative estimate and a local record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


public structure Separated (c : ℂ) (p m : ℕ) (d : ℝ) : Prop where
  initial : ∀ i < m, d ≤ ‖critical i c‖^2
  shifted : ∀ i < m, d ≤ ‖(quad c)^[i] (critical p c)‖^2

namespace Separated
variable (U₀ : Separated c p m d)
include U₀

public lemma mono (l : r ≤ d) : Separated c p m r :=
  ⟨fun _ j ↦ l.trans (U₀.initial _ j),fun _ j ↦ l.trans (U₀.shifted _ j)⟩

public theorem derivative (s : c ∉ attracting) (a : 0 < A) (v : 0 < d)
    (h : Low c A (p+m)) (l : d ≤ dist (critical p c) c) :
    d * ‖dyn c p‖ ≤ 4096*A*dist (critical p c) c := by
  have b := norm_pos_iff.mpr (no_short_of_out s (p+m)).nonzero
  have q : ∀ i ≤ m, d ≤ dist ((quad c)^[i] (critical p c)) c := by
    rintro (_|i) j
    · exact l
    rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact U₀.shifted i j
  have t := lower v (div_pos b a) (fun i j ↦ (div_le_iff₀ a).mpr
    (by rw [mul_comm]; exact h i (by omega))) U₀.initial q
  have y : 0 < ‖deriv ((quad c)^[m]) (critical p c)‖ := by
    rw [add_comm p,dyn_add,norm_mul] at b
    exact pos_of_mul_pos_left b (norm_nonneg _)
  rw [add_comm p,dyn_add,norm_mul,← mul_div_assoc,div_le_iff₀ a] at t
  apply le_of_mul_le_mul_left _ y
  linarith only [t]

public theorem scaled (s : c ∉ attracting) (a : 0 < A) (v : 0 < d)
    (h : Low c A (p+m)) (l : 32768*A*L*dist (critical p c) c < d) :
    Gap.Local.Scaled c p (2*A) L := by
  have u := injective s a v h U₀.initial U₀.shifted
  have y := norm_pos_iff.mpr (no_short_of_out s p).nonzero
  intro i j k
  apply Younger.shift s a.le h j
  apply (physical_growth (fun x _ ↦ iterate_entire c m x (mem_univ _)) u ?_).2
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right l y,mul_le_mul_of_nonneg_left k a.le]

end Separated

end Cascade

end
end MandelbrotArea.Periods.Surgery
