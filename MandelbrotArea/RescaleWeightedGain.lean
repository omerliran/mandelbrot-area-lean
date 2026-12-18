module

public import MandelbrotArea.RescaleWeightedContact
public import MandelbrotArea.RescaleRecordWindow
public import MandelbrotArea.RescaleSparse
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Gains at derivative records with a distance weight
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Contraction.Carve
variable {η ι σ α β γ D H M : ℝ}

open Contacts
open Ramified.Landing.FullPull.Gap

public lemma WeightedLow.bounded (h : WeightedLow c A (n+1)) (s : NoShort c (n+1)) :
    ‖dyn c (n+1)‖ ≤ A := by
  have e := h 0 (Nat.zero_le _)
  rw [show critical 0 c = c from rfl,dist_self,max_eq_left dist_nonneg,
    show dyn c 0 = 1 from rfl,norm_one,mul_one,mul_comm A] at e
  exact le_of_mul_le_mul_left e (active_dist s)

public theorem weighted_quiet (s : c ∈ exceptional) (g : ¬Ample c)
    (a : 1 ≤ A) (p : 0 < δ) :
    ∀ᶠ n in atTop, WeightedLow c A (n+1) → gain c n < δ := by
  obtain ⟨K,k,t⟩ := forced_marked p
  obtain ⟨M,o,h⟩ := weighted_isolated (travelCost δ) k a
  filter_upwards [t s g (one_pos.trans_le a) o] with n v
  intro l
  by_contra! u
  have S : NoShort c (n+1) := fun _ _ b ↦ s.2 (mem_iUnion.mpr ⟨_,b⟩)
  obtain ⟨R,r,D,e,w,m,x⟩ := v (l.bounded S) u
  exact h S l w m e x

public theorem weighted_coverage (s : c ∈ exceptional) (a : 1 ≤ A) (p : 0 < δ)
    (u : ∃ᶠ n in atTop, WeightedLow c A (n+1) ∧ δ ≤ gain c n) : Ample c := by
  by_contra g
  obtain ⟨_,⟨x,y⟩,t⟩ := (u.and_eventually (weighted_quiet s g a p)).exists
  exact y.not_gt (t x)

public lemma WeightedLow.away (h : WeightedLow c A (n+1)) (s : c ∈ exceptional)
    (a : 1 ≤ A) (t : 1 ≤ K * ‖critical n c‖) :
    Low c (4*K^2*A) (n+1) := by
  have J : 1 ≤ K^2*dist (critical (n+1) c) c := by
    rw [square_distance,← mul_pow]
    exact one_le_pow₀ t
  intro i d
  apply le_of_mul_le_mul_left _ (active_dist
    (show NoShort c (n+1) from fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩)))
  have u (j) : dist (critical j c) c ≤ 4 := by
    cases j with
    | zero => simp [critical]
    | succ j =>
      rw [square_distance]
      exact (pow_le_pow_left₀ (norm_nonneg _) (critical_bound s.1 j) 2).trans (by norm_num)
  have e := max_le (u (n+1)) (u i)
  have B := mul_nonneg (zero_le_one.trans a) (norm_nonneg (dyn c i))
  linarith only [h i d,mul_le_mul_of_nonneg_right e B,mul_le_mul_of_nonneg_right J B]

public lemma weighted_factor (a : 1 ≤ A) (w : 1 ≤ K) : 1 ≤ 4*K^2*A :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ w)) a

public theorem weighted_forward (s : InfiniteReturns c) (g : ¬Ample c)
    (a : 1 ≤ A) (p : 0 < δ) (m : ℕ) :
    ∀ᶠ n in atTop, WeightedLow c A (n+1) →
      ∀ i, n ≤ i → i ≤ n+m → gain c i < δ := by
  obtain ⟨q,Q,U,V,t⟩ := frequently_atTop.mp (infinite_iff.mp s) (m+1)
  obtain ⟨r,o,e⟩ := label_radius s t
  let K := max 1 (1/r)
  have k : 1 ≤ K := le_max_left _ _
  have b := s.exceptional_mem
  filter_upwards [weighted_quiet b g a p,
    block_labels s g t (one_pos.trans_le a) p m,
    shifted_quiet b g (weighted_factor a k) p m] with n w z y
  intro l i h u
  rcases h.eq_or_lt with rfl|h
  · exact w l
  by_cases v : ‖critical n c‖ < r
  · by_contra! j
    have Z := z (l.bounded (fun _ _ x ↦ b.2 (mem_iUnion.mpr ⟨_,x⟩))) i h.le u j
    have O := Nat.le_of_dvd (by omega) (Nat.dvd_sub Z (e n v))
    omega
  have H : 1 ≤ K*‖critical n c‖ :=
    ((div_le_iff₀ o).mp (le_max_right 1 (1/r))).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt v) (zero_le_one.trans k))
  have Z := y (l.away b a H) (i-n) (by omega)
  rwa [show n+(i-n)=i by omega] at Z

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
