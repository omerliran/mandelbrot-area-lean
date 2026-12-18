module

public import MandelbrotArea.RescaleEarlier
public import MandelbrotArea.DefectScales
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
# Uniform bounds at displaced dynamical base points
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Rigidity

public lemma avoids_early (h : Nearest c n r) (l : i < n)
    (x : ℂ) (a : x ∈ ball c r) : (quad c)^[i] x ≠ 0 :=
  fun e ↦ (mem_ball.mp a).not_ge (h.minimum x ⟨i,l,e⟩)

/-- The phases at our new base point remain uniformly bounded even
though the final iterate may be large there. -/
public lemma bounded_before (h : Nearest c n r) (l : i+1 < n)
    (p : w ∈ ball c (safe r)) : ‖(quad c)^[i] w‖ ≤ 96 := by
  let y := critical (n-1) c
  have m : 0 < n := by omega
  have k : 1/2 ≤ ‖y‖ := Contacts.Folds.last_large h.first m
  have b : 0 < ‖y‖ := by linarith
  have d : y ≠ 0 := norm_pos_iff.mp b
  have v : quad c y = 0 := by
    change critical (n-1+1) c = 0
    rw [Nat.sub_add_cancel m,h.first.hit]
  let G := fun z ↦ (quad c)^[i] z / y
  have a : AnalyticOnNhd ℂ G (ball c r) :=
    fun z _ ↦ (iterate_entire _ _ z (mem_univ _)).div_const
  have u : ∀ z ∈ ball c r, G z ≠ 0 := fun z t ↦
    div_ne_zero (avoids_early h (by omega : i < n) z t) d
  have t (z) (v' : z ∈ ball c r) : G z ≠ 1 := by
    intro e
    exact avoids_early h l z v' (by rw [iterate_succ_apply',(div_eq_one_iff_eq d).mp e,v])
  have F := (Transverse.Post.of_center h.first.hit h.first.earlier).bounded
  have z : ‖G c‖ ≤ 4 := by
    unfold G
    rw [norm_div,← critical_eq,div_le_iff₀ b]
    linarith only [F _ (show i ≤ n by omega),k]
  have s := omitted_bound a h.positive u t (by norm_num : (1:ℝ) ≤ 4) z p
  unfold G at s
  rw [norm_div,div_le_iff₀ b] at s
  have g : ‖y‖ ≤ 2 := F _ (Nat.sub_le n 1)
  linarith only [s,g]

public theorem bounded_all (h : Nearest c n r) (l : i < n)
    (p : w ∈ ball c (safe r)) : ‖(quad c)^[i] w‖ ≤ 10000 := by
  have y : ‖c‖ ≤ 2 :=
    (Transverse.Post.of_center h.first.hit h.first.earlier).bounded 0 (Nat.zero_le _)
  cases i with
  | zero =>
    have d : r ≤ ‖c‖ := by simpa using h.minimum 0 ⟨0,l,rfl⟩
    have e := mem_ball.mp (safe_sub h.positive p)
    rw [dist_eq_norm] at e
    change ‖w‖ ≤ _
    linarith only [y,d,e,norm_sub_norm_le w c]
  | succ i =>
    rw [iterate_succ_apply',quad]
    apply (norm_add_le _ _).trans
    rw [norm_pow]
    linarith only [y,pow_le_pow_left₀ (norm_nonneg _) (bounded_before h l p) 2]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
