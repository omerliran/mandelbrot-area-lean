module

public import MandelbrotArea.RescaleUpperProduct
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
# A moving length estimate from products along the critical orbit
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

open Ramified.Landing.FullPull.Gap

public lemma product_floor (s : c ∈ exceptional) (o : 1 ≤ C)
    (p : 0 < b) (q : 0 < K) (e : (quad c)^[n] z = 0)
    (u : ‖z‖ ≤ C*b) (h : ∀ i ≤ j, b * upperProduct c (C^2*K*b) i ≤ K) :
    ‖mulAt c z (j+1)‖ ≤ 2*C*K := by
  have t := one_pos.trans_le o
  let ε := C^2*K*b
  have v : 0 ≤ ε := by unfold ε; positivity
  have L (i) (w : i < j) : ‖z‖^2 * upperProduct c ε i ≤ ε := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) u 2)
      (product_nonneg v c i)).trans
    unfold ε
    linarith only [mul_le_mul_of_nonneg_left (h i w.le) (show 0 ≤ C^2*b by positivity)]
  apply (shadow_product s v e L).2.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2))
    (product_nonneg v _ _)).trans
  unfold ε
  linarith only [mul_le_mul_of_nonneg_left (h j le_rfl) t.le]

/-- With a margin prescribed in advance, failure of coverage forces
arbitrarily large products, unless *all* the gains in the indicated
interval together still fall below that margin. -/
public theorem product_window (p : 0 < δ) (y : 0 < η) (t : η < 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c → ∀ K : ℝ, 0 < K →
      ∀ᶠ i : ℕ in atTop, ∀ {n m : ℕ} {b : ℝ}, Guided c n i b η → m ≤ i →
        (∀ j ≤ m, b * upperProduct c (A*K*b) j ≤ K) →
        proximity c i < (1+δ)*proximity c (i+1+m) := by
  obtain ⟨C,o,U⟩ := fast_at_scale p y t
  have d := one_pos.trans_le o
  refine ⟨_,one_le_pow₀ o (n:=2),?_⟩
  intro c s f K q
  filter_upwards [U s.2 f (2*C*K) (by positivity)] with i h
  intro n m b g l v
  by_contra! H
  obtain ⟨z,j,r,e,W,Z⟩ := h g l H
  exact Z.not_ge (product_floor s o g.pos q e W (fun _ a ↦ v _ (a.trans r)))

public theorem four_window (s : c ∈ exceptional) (f : ¬Ample c)
    (p : 0 < δ) (y : 0 < η) (t : η < 1) (q : 0 < K) :
    ∀ᶠ i : ℕ in atTop, ∀ {n m : ℕ} {b : ℝ}, Guided c n i b η → m ≤ i →
      4^m*b ≤ K → proximity c i < (1+δ)*proximity c (i+1+m) := by
  obtain ⟨A,o,U⟩ := product_window p y t
  filter_upwards [U s f K q] with i h
  intro n m b g l v
  have k := one_pos.trans_le o
  have r := g.pos
  apply h g l
  intro j w
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((product_le (by positivity) _ _).trans
    (pow_le_pow_right₀ (by norm_num) w)) r.le).trans v

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
