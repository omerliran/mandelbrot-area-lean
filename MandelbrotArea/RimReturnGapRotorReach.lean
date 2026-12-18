module

public import MandelbrotArea.RimReturnGapRotorLimit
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
# Locating the marked preimage at any prefix of a guided return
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

namespace Rotor
variable {θ ν μ : ℝ}

@[expose] public def reach (η : ℝ) : ℝ :=
  1/η^3 + 128*(1/η^3+2)/η^4

public lemma first_point (Y : Expansion.Pullback c y n d f) (o : f 0 = c)
    (j : 8*η*‖deriv f 0‖ ≤ L^2) (p : 0 < η)
    (M : u ∈ disk) (F : ‖u‖ = 1-η) (w : i ≤ n) :
    dist ((quad c)^[i] (f u)) (critical i c) ≤ (1/η^3)*‖dyn c i‖*L^2 := by
  have Z := prefix_sheet Y w
  have V := Univalent.growth Z.ana Z.inj (mem_ball_zero_iff.mp M)
  rw [← dist_eq_norm,origin_slope Y o,comp_apply,comp_apply,o,← critical_eq,F,
    sub_sub_cancel,le_div_iff₀ (by positivity)] at V
  field_simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<8 by norm_num)
  linarith only [mul_le_mul_of_nonneg_left V p.le,
    mul_le_mul_of_nonneg_left j (norm_nonneg (dyn c i)),
    show 0 ≤ ‖dyn c i‖ * ‖deriv f 0‖ * η^2 by positivity,
    show 0 ≤ ‖dyn c i‖*L^2 by positivity]

public lemma second_point (G : Expansion.Pullback c w k B g) (V : ‖v‖ ≤ 1/2)
    (l : i ≤ k) :
    dist ((quad c)^[i] (g v)) ((quad c)^[i] (g 0)) ≤
      2*‖mulAt c (g 0) i‖*‖deriv g 0‖ := by
  have S := prefix_sheet G l
  have X := Univalent.growth S.ana S.inj (V.trans_lt (by norm_num))
  rw [← dist_eq_norm,prefix_slope G i origin,comp_apply,comp_apply,
    le_div_iff₀ (sq_pos_of_pos (by linarith only [V]))] at X
  have Q : (1/2:ℝ)^2 ≤ (1-‖v‖)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [V]) _
  linarith only [X,mul_le_mul_of_nonneg_left Q
    (dist_nonneg (x:=(quad c)^[i] (g v)) (y:=(quad c)^[i] (g 0))),
    mul_le_mul_of_nonneg_right V
      (mul_nonneg (norm_nonneg (mulAt c (g 0) i)) (norm_nonneg (deriv g 0)))]

public lemma following (s : NoShort c (k+1)) (p : 0 < η) (t : 0 < L)
    (Y : Expansion.Pullback c y n d f) (o : f 0 = c)
    (j : 8*η*‖deriv f 0‖ ≤ L^2) (M : u ∈ disk) (F : ‖u‖ = 1-η)
    (G : Expansion.Pullback c w k (L/2) g) (W : ‖w‖ ≤ L/4)
    (Z : g 0 = f u) (V : ‖v‖ ≤ 1/2) (a : k ≤ n) (l : i ≤ k) :
    dist ((quad c)^[i] (g v)) (critical i c) ≤ reach η*‖dyn c i‖*L^2 := by
  have A := first_point Y o j p M F (Nat.zero_le n)
  simp [dyn,orbit,critical_eq] at A
  rw [← one_div] at A
  have Q : ‖deriv g 0‖ ≤ 4*(1/η^3+2)*L^2 := by
    have U := shift_width s t W G
    rw [Z] at U
    linarith only [A,U]
  have E := (travel_slope Y (l.trans a) (mem_ball_zero_iff.mp M) le_rfl).2
  rw [F,sub_sub_cancel,o,← Z] at E
  have R : ‖mulAt c (g 0) i‖ ≤ 16*‖dyn c i‖/η^4 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact E
  apply (dist_triangle _ ((quad c)^[i] (g 0)) _).trans
  apply (add_le_add ((second_point G V l).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤2)) Q
    (norm_nonneg _) (by positivity))) (show dist ((quad c)^[i] (g 0)) (critical i c) ≤
      (1/η^3)*‖dyn c i‖*L^2 by rw [Z]; exact first_point Y o j p M F (l.trans a))).trans
  unfold reach
  exact le_of_eq (by ring)

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
