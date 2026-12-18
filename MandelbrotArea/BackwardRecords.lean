module

public import MandelbrotArea.BackwardUniform
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Time-independent control of derivatives at preimages of zero from a single orbit
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

public theorem uniform_bound (p : Clear c (quad c z) n r) (s : NoShort c (n+1))
    (u : 0 < r) (h : 0 < ‖z‖) (k : (quad c)^[n+1] z = 0) :
    r ≤ (r+10^59*‖z‖)*‖mulAt c z (n+1)‖ := by
  let R := r/10^60
  have d : 0 < R := by unfold R; positivity
  have q : r = 10^60*R := by unfold R; ring
  have t : Clear c (quad c z) n (10^60*R) := by rwa [← q]
  rw [iterate_succ_apply] at k
  have b := uniform t d (s.weaken (Nat.le_succ _)) k (by simpa using d)
  have x := b.linear (s _ le_rfl) h
  rw [q]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 127)
  linarith only [x,mul_nonneg (norm_nonneg z) (norm_nonneg (mulAt c z (n+1)))]

@[expose] public def cost (n : ℕ) : ℝ :=
  min (8*((Nat.log 2 n:ℝ)+2)^2) (10^59)

public lemma cost_pos (n : ℕ) : 0 < cost n := by
  unfold cost
  positivity

public theorem record_bound (p : Clear c (quad c z) n r) (s : NoShort c (n+1))
    (u : 0 < r) (h : 0 < ‖z‖) (k : (quad c)^[n+1] z = 0) :
    r ≤ (r+cost n*‖z‖)*‖mulAt c z (n+1)‖ := by
  have a := exact_bound p s u h (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) k
  push_cast at a
  rw [show (Nat.log 2 n:ℝ)+1+1 = (Nat.log 2 n:ℝ)+2 by ring] at a
  unfold cost
  rcases le_total (8*((Nat.log 2 n:ℝ)+2)^2) (10^59) with e|e
  · rwa [min_eq_left e]
  rw [min_eq_right e]
  exact uniform_bound p s u h k

public lemma nonzero (s : NoShort c (n+1)) (k : (quad c)^[n+1] z = 0) : 0 < ‖z‖ := by
  rw [norm_pos_iff]
  rintro rfl
  have v : mulAt c 0 (n+1) = 0 := by
    rw [NeutralCycle.weight_add c 0 n 1,mulAt_step c 0 0]
    simp [point]
  exact s _ le_rfl ⟨0,by rw [(state _ _ _).1,k],by
    change ‖mulAt c 0 (n+1)‖ < 1
    simp [v]⟩

public theorem record_landing (s : InfiniteReturns c) (h : (quad c)^[n+1] z = 0)
    (v : ∀ j : ℕ, 0 < j → j ≤ n → ‖z‖ ≤ ‖(quad c)^[j] z‖) :
    1 ≤ (1+cost n)*‖mulAt c z (n+1)‖ := by
  have t := no_short s (n+1)
  have e := nonzero t h
  have p : Clear c (quad c z) n ‖z‖ :=
    fun j b ↦ by rw [← iterate_succ_apply]; exact v (j+1) (Nat.succ_pos _) b
  apply le_of_mul_le_mul_left _ e
  convert record_bound p t e e h using 1 <;> ring

end
end MandelbrotArea.Periods.Backward
