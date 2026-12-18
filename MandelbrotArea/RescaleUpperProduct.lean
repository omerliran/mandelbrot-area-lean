module

public import MandelbrotArea.RescaleFastDrop
public import MandelbrotArea.RescaleLocal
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

/-!
# An upper product along the single critical orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

/-- A cutoff on the additional error per step. For a preimage of
zero both orbits lie in the closed radius-two disk. -/
@[expose] public def factorAt (c : ℂ) (ε : ℝ) (i : ℕ) :=
  min 4 (2*(‖critical i c‖+ε))

@[expose] public def upperProduct (c : ℂ) (ε : ℝ) (i : ℕ) :=
  ∏ l ∈ Finset.range i, factorAt c ε l

public lemma product_step (c : ℂ) (ε : ℝ) (i : ℕ) :
    upperProduct c ε (i+1) = factorAt c ε i * upperProduct c ε i := by
  rw [upperProduct,Finset.prod_range_succ,mul_comm]
  rfl

public lemma factor_nonneg (p : 0 ≤ ε) (c : ℂ) (i : ℕ) : 0 ≤ factorAt c ε i :=
  le_min (by norm_num) (by positivity)

public lemma product_nonneg (p : 0 ≤ ε) (c : ℂ) (i : ℕ) : 0 ≤ upperProduct c ε i :=
  Finset.prod_nonneg fun _ _ ↦ factor_nonneg p _ _

public lemma product_le (p : 0 ≤ ε) (c : ℂ) (i : ℕ) : upperProduct c ε i ≤ 4^i := by
  induction i with
  | zero => simp [upperProduct]
  | succ i h =>
    rw [product_step,pow_succ']
    exact mul_le_mul (min_le_left _ _) h (product_nonneg p _ _) (by norm_num)

public lemma one_step (s : c ∈ exceptional) (p : 0 ≤ ε)
    (b : ‖x‖ ≤ 2) (u : dist x (critical i c) ≤ ε) :
    dist (quad c x) (critical (i+1) c) ≤ factorAt c ε i * dist x (critical i c) ∧
    2*‖x‖ ≤ factorAt c ε i := by
  have t := critical_bound s.1 i
  have y : ‖x‖ ≤ ‖critical i c‖+ε := by
    rw [dist_eq_norm] at u
    linarith only [u,norm_sub_norm_le x (critical i c)]
  constructor
  · have g : quad c x - critical (i+1) c = (x+critical i c)*(x-critical i c) := by
      simp only [quad,critical]
      ring
    rw [dist_eq_norm,g,norm_mul,dist_eq_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (le_min (by linarith only [t,b]) (by linarith only [y,p]))
  exact le_min (by linarith only [b]) (by linarith only [y])

public theorem shadow_product (s : c ∈ exceptional) (p : 0 ≤ ε)
    (e : (quad c)^[n] z = 0)
    (h : ∀ i < j, ‖z‖^2 * upperProduct c ε i ≤ ε) :
    dist ((quad c)^[j+1] z) (critical j c) ≤ ‖z‖^2 * upperProduct c ε j ∧
    ‖mulAt c z (j+1)‖ ≤ 2*‖z‖ * upperProduct c ε j := by
  induction j with
  | zero =>
    have Y : ‖mulAt c z 1‖ = 2*‖z‖ := by simp [mulAt,orbit]
    simp [upperProduct,Y,quad,critical,dist_eq_norm]
  | succ j ih =>
    obtain ⟨L,Q⟩ := ih (fun i k ↦ h i (by omega))
    have U : ‖(quad c)^[j+1] z‖ ≤ 2 := root_bounded s.1 e _
    obtain ⟨G,T⟩ := one_step s p U (L.trans (h j (Nat.lt_succ_self _)))
    rw [product_step,iterate_succ_apply',mulAt_step,norm_mul,norm_mul,Complex.norm_two]
    constructor
    · rw [mul_left_comm]
      exact G.trans (mul_le_mul_of_nonneg_left L (factor_nonneg p _ _))
    rw [mul_left_comm (2*‖z‖)]
    exact mul_le_mul T Q (norm_nonneg _) (factor_nonneg p _ _)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
