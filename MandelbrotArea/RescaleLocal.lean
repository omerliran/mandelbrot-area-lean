module

public import MandelbrotArea.RescaleBuffer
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
# Uniform bounds near depth-n roots at the original parameter
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity

public lemma outside_small (h : c ∉ attracting) : 1/4 ≤ ‖c‖ := by
  by_contra! s
  apply h
  refine mem_iUnion.mpr ⟨1,disk_attracts (z:=0) (by positivity : 0 < 1/4+‖c‖)
    (R:=1/2) (by linarith) ?_⟩
  intro z v
  rw [mem_closedBall_zero_iff,iterate_one,quad]
  apply (norm_add_le _ _).trans
  rw [norm_pow]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp v).le 2]

public lemma root_bounded (s : c ∈ M) (d : (quad c)^[n] x = 0) : x ∈ body c := by
  have v := (body_iff s).mp (origin s)
  have u := value_iter c x n
  change value c ((quad c)^[n] x) = _ at u
  rw [d,v] at u
  apply (body_iff s).mpr
  exact le_antisymm (value_le _ _) (le_of_not_gt fun h ↦
    (pow_lt_one₀ (value_pos _ _).le h (by positivity : (2:ℕ)^n ≠ 0)).ne u.symm)

/-- Earlier iterates are bounded also near a preimage at the original
parameter. The parameter need not be a center. -/
public theorem near_root (s : c ∈ exceptional) (d : (quad c)^[n] x = 0)
    (p : 0 < r) (f : ∀ i < n, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0)
    (a : w ∈ ball x (safe r)) (l : i+1 < n) :
    ‖(quad c)^[i] w‖ ≤ 96 := by
  let y := (quad c)^[n-1] x
  have t : quad c y = 0 := by
    unfold y
    rw [← iterate_succ_apply' (quad c) (n-1) x,show (n-1).succ = n by omega,d]
  have k : 1/2 ≤ ‖y‖ := by
    have e : ‖y‖^2 = ‖c‖ := by
      have u := congrArg norm (eq_neg_of_add_eq_zero_left t)
      rwa [norm_pow,norm_neg] at u
    nlinarith only [e,outside_small s.2,norm_nonneg y]
  have b : 0 < ‖y‖ := by linarith
  have v := norm_pos_iff.mp b
  let G := fun z ↦ (quad c)^[i] z / y
  have u : AnalyticOnNhd ℂ G (ball x r) :=
    fun z _ ↦ (iterate_entire _ _ z (mem_univ _)).div_const
  have b' : ∀ z ∈ ball x r, G z ≠ 0 := fun z h ↦
    div_ne_zero (f i (by omega) z h) v
  have t' (z) (m : z ∈ ball x r) : G z ≠ 1 := by
    intro e
    exact f _ l z m (by rw [iterate_succ_apply',(div_eq_one_iff_eq v).mp e,t])
  have F (j : ℕ) : ‖(quad c)^[j] x‖ ≤ 2 := root_bounded s.1 d j
  have z : ‖G x‖ ≤ 4 := by
    unfold G
    rw [norm_div,div_le_iff₀ b]
    linarith only [F i,k]
  have e := omitted_bound u p b' t' (by norm_num : (1:ℝ) ≤ 4) z a
  unfold G at e
  rw [norm_div,div_le_iff₀ b] at e
  have g : ‖y‖ ≤ 2 := F (n-1)
  linarith only [e,g]

public theorem displaced (s : c ∈ exceptional) (d : (quad c)^[n] x = 0)
    (p : 0 < r) (f : ∀ i < n, ∀ z ∈ ball x r, (quad c)^[i] z ≠ 0)
    (a : w ∈ ball x (safe r)) (l : i < n) :
    ‖(quad c)^[i] w‖ ≤ 10000 := by
  cases i with
  | zero =>
    have e : r ≤ dist (0:ℂ) x := le_of_not_gt fun t ↦ f 0 l _ (mem_ball.mpr t) rfl
    rw [dist_zero_left] at e
    have h := mem_ball.mp (safe_sub p a)
    rw [dist_eq_norm] at h
    have m : ‖x‖ ≤ 2 := root_bounded s.1 d 0
    change ‖w‖ ≤ _
    linarith only [m,h,e,norm_sub_norm_le w x]
  | succ i =>
    rw [iterate_succ_apply',quad]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    have m : ‖c‖ ≤ 2 := critical_bound s.1 0
    linarith only [m,pow_le_pow_left₀ (norm_nonneg _) (near_root s d p f a l) 2]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
