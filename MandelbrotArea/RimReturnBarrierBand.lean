module

public import MandelbrotArea.RimReturnBarrierLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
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
# Upper and lower derivative bounds from precritical clearance
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Barrier

public theorem high (s : InfiniteReturns c) (e : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {n}, M < ‖dyn c (n+1)‖ →
      ∃ j ≤ 2*n+1, ∃ z ∈ ball c (η*‖critical n c‖^2), (quad c)^[j] z = 0 := by
  let K : ℝ := 2*10^121
  have b : 1 ≤ K := by norm_num [K]
  have q := Real.log_nonneg b
  have k := Real.log_nonneg (show 1 ≤ 1+1/η from le_add_of_nonneg_right (by positivity))
  let M := 1056*(Real.log K+Real.log (1+1/η)+12)/η
  refine ⟨M,by unfold M;positivity,?_⟩
  intro n l
  obtain ⟨m,d,y,a,t⟩ := nearby s n
  let R := dist (critical (n+1) c) c
  have H : R = ‖critical n c‖^2 := by
    unfold R
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  rw [← H]
  have r : 0 < R := by rw [H]; exact sq_pos_of_pos (norm_pos_iff.mpr (s.no_center n))
  have u := mul_pos e r
  by_contra! h
  have w : η*R ≤ dist y c := by
    by_contra! f
    exact h m (by omega) y (mem_ball.mpr f) a
  have E := logarithmic (Nat.succ_pos n) u (dist_pos.mp (u.trans_le w)) a
    (fun i g ↦ h i (by omega))
  have y₀ : R ≤ (1/η)*dist y c := by
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ e]
    linarith only [w]
  have A := ratio_bound r (u.trans_le w) b t (by positivity) y₀
  have B := E.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left A 12) (by positivity))
  change η*R*‖dyn c (n+1)‖ ≤ 1056*R*_ at B
  have P := (div_lt_iff₀ e).mp l
  linarith only [B,mul_lt_mul_of_pos_left P r]

public theorem band (s : InfiniteReturns c) (e : 0 < η) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {n U},
      IsPreconnected U → c ∈ U → critical (n+1) c ∈ U →
      U ⊆ closedBall c (256*‖critical n c‖^2) →
      (∀ j ≤ 2*n+1, ∀ z ∈ Shape.tube U (η*‖critical n c‖^2), (quad c)^[j] z ≠ 0) →
      δ ≤ ‖dyn c (n+1)‖ ∧ ‖dyn c (n+1)‖ ≤ M := by
  obtain ⟨δ,d,h⟩ := separates s e
  obtain ⟨M,m,g⟩ := high s e
  refine ⟨δ,M,d,m,?_⟩
  intro n U p a b l V
  constructor
  · by_contra! t
    obtain ⟨j,w,z,i,f⟩ := h t p a b l
    exact V j w z i f
  by_contra! t
  obtain ⟨j,w,z,i,f⟩ := g t
  exact V j w z ⟨c,a,mem_ball.mp i⟩ f

end Barrier

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
