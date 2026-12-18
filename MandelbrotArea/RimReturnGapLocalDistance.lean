module

public import MandelbrotArea.RimReturnGapLocalChart
import Ray.Analytic.Log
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
# Positions on a thick path give comparisons in a disk about the terminal orbit point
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Local
open Rescaling Rescaling.Growth
variable {ι σ γ : ℝ}

/-- Keep the complex displacement in the obstruction estimate.
This is relevant when the next derivative is very small. -/
public lemma precise (s : NoShort c (n+1)) (e : 0 < η) (a : η ≤ K) (k : 1 ≤ K)
    (l : 0 < d) (o : 0 < ι) (b : ClearDisk c n (ι*d))
    (u : z ∈ Tube c {y | Preimages.Earlier c n y} K η d)
    (v : 0 < σ) (w : σ ≤ 1) (y : 2*σ*K ≤ Growth.cut K η ι) :
    ∃ m ≤ n, σ * ‖dyn c m‖ ≤ 64*‖deriv ((quad c)^[n]) z‖ ∧
      dist (critical m c) ((quad c)^[n] z) ≤ 8*K*d*‖deriv ((quad c)^[n]) z‖ := by
  by_cases h : z = c
  · subst z
    refine ⟨n,le_rfl,?_,?_⟩
    · rw [(state c c n).2.deriv]
      change σ*‖dyn c n‖ ≤ 64*‖dyn c n‖
      exact mul_le_mul_of_nonneg_right (by linarith only [w]) (norm_nonneg _)
    rw [critical_eq,dist_self]
    positivity
  have j := dist_pos.mpr h
  have t := Growth.slope_pos e l u
  let r := 8*dist z c*‖deriv ((quad c)^[n]) z‖
  have P : 0 < r := by unfold r;positivity
  obtain ⟨m,X,g,U,Y,V⟩ := moving_block (x:=z) (c:=c) (n:=n) P le_rfl (by
    rw [Nat.sub_self,iterate_zero_apply]
    unfold r
    linarith only [mul_pos j t])
  have Z : 2*(σ*dist z c) ≤ Growth.cut K η ι * d := by
    linarith only [mul_le_mul_of_nonneg_right y l.le,mul_le_mul_of_nonneg_left u.1 v.le]
  have J := Z.trans (mul_le_mul_of_nonneg_right (cut_le e a o) l.le)
  have E : σ*dist z c ≤ dist (g 0) c := by
    rw [Y]
    rcases X.eq_or_lt with rfl|X
    · rw [Nat.sub_self,iterate_zero_apply]
      exact mul_le_of_le_one_left j.le w
    exact (show σ*dist z c ≤ Growth.cut K η ι*d by linarith only [Z,mul_pos v j]).trans
      (tube_orbit s e a l o b u (by omega) (by omega))
  obtain ⟨Q,F⟩ := Rescaling.crossing U V (mul_pos v j)
    ((b.injective X).mono (ball_subset_ball J)) E
  refine ⟨m,X,?_,Q.le.trans ?_⟩
  · apply le_of_mul_le_mul_left _ j
    unfold r at F
    linarith only [F]
  unfold r
  linarith only [mul_le_mul_of_nonneg_right u.1 t.le]

public lemma step_distance {r : ℝ} (k : 0 ≤ K) (d₀ : 0 < d) (t : 0 < ι)
    (x : dist (critical m c) (critical n c) ≤ K*(d*‖dyn c n‖))
    (y : ι * (d * ‖dyn c n‖) ≤ 4 * ‖critical n c‖)
    (u : K * (2 + K * (4 / ι)) ≤ 2*r) :
    dist (critical (m+1) c) (critical (n+1) c) ≤ r*d*‖dyn c (n+1)‖ := by
  have h : ‖critical m c + critical n c‖ ≤
      (2 + K * (4 / ι))*‖critical n c‖ := by
    have b := norm_sub_norm_le (critical m c) (critical n c)
    rw [dist_eq_norm] at x
    have V : d * ‖dyn c n‖ ≤ 4 / ι * ‖critical n c‖ := by
      rw [div_mul_eq_mul_div,le_div_iff₀' t]
      exact y
    linarith only [norm_add_le (critical m c) (critical n c),b,x,
      mul_le_mul_of_nonneg_left V k]
  rw [Rescaling.critical_step,critical_eq (m+1),critical_eq (n+1),
    iterate_succ_apply',iterate_succ_apply',← critical_eq,← critical_eq,quad,quad,
    dist_eq_norm,add_sub_add_right_eq_sub,sq_sub_sq, norm_mul,← dist_eq_norm]
  have B := mul_le_mul x h (norm_nonneg _) (show 0 ≤ K*(d*‖dyn c n‖) by positivity)
  linarith only [B,mul_le_mul_of_nonneg_right u
    (show 0 ≤ d*‖dyn c n‖*‖critical n c‖ by positivity)]

end Local

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
