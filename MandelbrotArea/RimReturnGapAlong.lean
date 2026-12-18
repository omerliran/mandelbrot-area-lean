module

public import MandelbrotArea.RimReturnGapSamples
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
# Two-sided propagation of all prefix moduli and derivatives on an inverse chart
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

public theorem travel_value (Y : Expansion.Pullback c y n d f) (h : u ∈ disk)
    (p : i < n) :
    ‖(quad c)^[i] (f 0)‖ ≤ stretch ‖u‖ * ‖(quad c)^[i] (f u)‖ ∧
    ‖(quad c)^[i] (f u)‖ ≤ stretch ‖u‖ * ‖(quad c)^[i] (f 0)‖ := by
  refine ⟨before Y h p,?_⟩
  have g := Backward.through Y (Nat.sub_le n i)
  rw [show n-(n-i)=i by omega] at g
  have e := (show Sheet _ from ⟨g.ana,g.inj⟩).outside
    (Backward.omit_origin g (Nat.sub_pos_of_lt p)) (mem_ball_zero_iff.mp h)
  rwa [comp_apply,comp_apply,dist_zero_right,dist_zero_right] at e

public theorem travel_slope (Y : Expansion.Pullback c y n d f) (p : i ≤ n)
    (q : r < 1) (h : ‖u‖ ≤ r) :
    (1-r)^4 * ‖mulAt c (f 0) i‖ ≤ 16 * ‖mulAt c (f u) i‖ ∧
    (1-r)^4 * ‖mulAt c (f u) i‖ ≤ 16 * ‖mulAt c (f 0) i‖ := by
  have a : u ∈ disk := mem_ball_zero_iff.mpr (h.trans_lt q)
  have T := sub_pos.mpr q
  obtain ⟨U,V⟩ := Overlap.compact (show Sheet _ from ⟨Y.ana,Y.inj⟩) q h
  obtain ⟨M,N⟩ := Overlap.compact (prefix_sheet Y p) q h
  rw [prefix_slope Y i origin,prefix_slope Y i a] at M N
  have D := pos_of_mul_pos_right (Y.pos.trans_eq (Y.slope origin).symm) (norm_nonneg _)
  constructor
  · apply le_of_mul_le_mul_right _ D
    linarith only [mul_le_mul_of_nonneg_right M (pow_nonneg T.le 3),
      mul_le_mul_of_nonneg_left V (norm_nonneg (mulAt c (f u) i))]
  apply le_of_mul_le_mul_right _ D
  linarith only [N,
    mul_le_mul_of_nonneg_left U (show 0 ≤ (1-r)^3 * ‖mulAt c (f u) i‖ by positivity)]

public theorem meet_slope (Y : Expansion.Pullback c y n d f) (M : u ∈ disk)
    (F : ‖u‖ = 1-η) (G : Expansion.Pullback c w k B g) (Z : g 0 = f u)
    (V : ‖v‖ ≤ 1/2) (h : k ≤ n) (p : i ≤ k) :
    η^4 * ‖mulAt c (f 0) i‖ ≤ 4096 * ‖mulAt c (g v) i‖ ∧
    η^4 * ‖mulAt c (g v) i‖ ≤ 4096 * ‖mulAt c (f 0) i‖ := by
  have A := travel_slope Y (p.trans h) (mem_ball_zero_iff.mp M) le_rfl
  rw [F,sub_sub_cancel] at A
  have D := travel_slope G p (by norm_num) V
  rw [Z] at D
  constructor
  · linarith only [A.1,D.1]
  linarith only [A.2,mul_le_mul_of_nonneg_left D.2 (by positivity : 0 ≤ η^4)]

public theorem meet_value (Y : Expansion.Pullback c y n d f) (M : u ∈ disk)
    (F : ‖u‖ = 1-η) (G : Expansion.Pullback c w k B g) (Z : g 0 = f u)
    (V : ‖v‖ ≤ 1/2) (h : k ≤ n) (p : i < k) :
    ‖(quad c)^[i] (f 0)‖ ≤ 9 * stretch (1-η) * ‖(quad c)^[i] (g v)‖ ∧
    ‖(quad c)^[i] (g v)‖ ≤ 9 * stretch (1-η) * ‖(quad c)^[i] (f 0)‖ := by
  have A := travel_value Y M (p.trans_le h)
  rw [F] at A
  have D := travel_value G (mem_ball_zero_iff.mpr (V.trans_lt (by norm_num))) p
  rw [Z] at D
  have J : stretch ‖v‖ ≤ 9 :=
    (stretch_mono (norm_nonneg _) V (by norm_num)).trans_eq (by norm_num [stretch])
  have W : 0 ≤ stretch (1-η) := sq_nonneg _
  constructor
  · linarith only [A.1,mul_le_mul_of_nonneg_left D.1 W,mul_le_mul_of_nonneg_right J
      (show 0 ≤ stretch (1-η) * ‖(quad c)^[i] (g v)‖ by positivity)]
  linarith only [A.2,D.2,mul_le_mul_of_nonneg_right J (norm_nonneg ((quad c)^[i] (f u)))]

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
