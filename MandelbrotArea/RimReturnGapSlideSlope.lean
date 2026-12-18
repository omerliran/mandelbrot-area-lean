module

public import MandelbrotArea.RimReturnGapCore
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
# Derivative bounds after approaching an obstruction from inside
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

public lemma split_slope (w : ℂ) (m k : ℕ) :
    ‖mulAt c w (m+(k+1))‖ = ‖mulAt c ((quad c)^[k+1] w) m‖ *
      (2*‖(quad c)^[k] w‖*‖mulAt c w k‖) := by
  rw [NeutralCycle.weight_add,mulAt_step,norm_mul,norm_mul,norm_mul,
    show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  rfl

public lemma approach_slope (s : NoShort c n) (a : 0 < η)
    (l : m < n) (e : n-m = k+1)
    (P : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (Q : Expansion.Pullback c (critical m c) m B G) (b : G 0 = c)
    (U : u ∈ disk) (T : ‖u‖ = 1-η) (X : x ∈ disk) (V : ‖x‖ = 1/4096)
    (j : G x = (quad c)^[k+1] (f u))
    (w : L ≤ 16*‖(quad c)^[k] (f u)‖) (h : ‖dyn c n‖ ≤ A*‖dyn c m‖) :
    L*‖mulAt c (f u) k‖ ≤ 1024*A/η := by
  have I := (pull_carry P U).1
  rw [T,z,sub_sub_cancel] at I
  have N : η*‖mulAt c (f u) n‖ ≤ 8*‖dyn c n‖ := I
  have M := (pull_carry Q X).2
  rw [V,b,j] at M
  have D : ‖dyn c m‖ ≤ 16*‖mulAt c ((quad c)^[k+1] (f u)) m‖ := by
    change ‖mulAt c c m‖ ≤ _
    linarith only [M,norm_nonneg (mulAt c c m)]
  have S := split_slope (c:=c) (f u) m k
  rw [show m+(k+1)=n by omega] at S
  rw [S] at N
  rw [le_div_iff₀ a]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (s.weaken l.le).nonzero)
  linarith only [N,h,mul_le_mul_of_nonneg_right w
    (show 0 ≤ η*‖dyn c m‖*‖mulAt c (f u) k‖ by positivity),
    mul_le_mul_of_nonneg_right D
      (show 0 ≤ η*‖(quad c)^[k] (f u)‖*‖mulAt c (f u) k‖ by positivity)]

public lemma approach_size (s : NoShort c n) (a : 0 < η)
    (P : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (U : u ∈ disk) (T : ‖u‖ = 1-η)
    (t : ‖dyn c m‖*(64*L^2) = 4096*η*d) (b : ‖dyn c m‖ ≤ 8*K*‖dyn c n‖) :
    dist (f u) c ≤ (K/η^3)*L^2 := by
  have G := Univalent.growth P.ana P.inj (mem_ball_zero_iff.mp U)
  rw [z,T,sub_sub_cancel,← dist_eq_norm,le_div_iff₀ (by positivity)] at G
  have H : dist (f u) c * η^2 ≤ ‖deriv f 0‖ :=
    G.trans (mul_le_of_le_one_right (norm_nonneg _) (by linarith only [a]))
  have D := P.slope origin
  rw [z] at D
  change ‖dyn c n‖ * ‖deriv f 0‖ = d at D
  have V : dist (f u) c * η^2 * ‖dyn c n‖ ≤ d := by
    linarith only [D,mul_le_mul_of_nonneg_right H (norm_nonneg (dyn c n))]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr s.nonzero)
  linarith only [t,mul_le_mul_of_nonneg_right V a.le,mul_le_mul_of_nonneg_right b
    (sq_nonneg L), mul_pos a P.pos]

public lemma scale_upper (p : 0 < d) (a : 0 < A)
    (t : ‖dyn c m‖*(64*L^2) = 4096*η*d) (b : ‖dyn c n‖ ≤ A*‖dyn c m‖)
    (q : η < 1) :
    ‖dyn c n‖*L^2 ≤ 64*A*d := by
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg L),
    congrArg (fun x : ℝ ↦ A*x) t, mul_lt_mul_of_pos_right q (mul_pos a p)]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
