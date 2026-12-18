module

public import MandelbrotArea.RimReturnGapAlong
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
# Critical returns and precritical landings with uniformly comparable orbits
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

/-- Only the terminal moduli differ. At all prior times the two orbits
have comparable moduli. The spatial derivatives are comparable even
at the terminal time. -/
public structure Matched (c y : ℂ) (k : ℕ) (L η : ℝ) : Prop where
  zero : (quad c)^[k] y = 0
  close : dist y c ≤ (9*(1/η^3)+16)*L^2
  values : ∀ i < k,
    ‖critical i c‖ ≤ 9 * stretch (1-η) * ‖(quad c)^[i] y‖ ∧
    ‖(quad c)^[i] y‖ ≤ 9 * stretch (1-η) * ‖critical i c‖
  slopes : ∀ i ≤ k,
    η^4 * ‖dyn c i‖ ≤ 4096 * ‖mulAt c y i‖ ∧
    η^4 * ‖mulAt c y i‖ ≤ 4096 * ‖dyn c i‖

public lemma Guided.matching (h : Guided c n k L η) (s : NoShort c (k+1)) :
    ∃ y, Matched c y k L η := by
  obtain ⟨_,f,Y,z,_,J,u,U,F,T⟩ := h.chart
  have a := h.small
  have p := h.pos
  have S₀ := Univalent.growth Y.ana Y.inj (mem_ball_zero_iff.mp U)
  rw [z,F,sub_sub_cancel,← dist_eq_norm,le_div_iff₀ (by positivity)] at S₀
  have G₀ : dist (f u) c ≤ (1/η^3)*L^2 := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left S₀ a.le,J,
      mul_nonneg a.le (norm_nonneg (deriv f 0)),
      mul_nonneg (sq_nonneg η) (norm_nonneg (deriv f 0))]
  let w := (quad c)^[k] (f u)
  have A : 0 < L/2 := by positivity
  have B (i) (q : i < k) : L/2 ≤ dist (critical i c) w := by
    have H := dist_triangle (critical i c) w 0
    rw [dist_zero_right,dist_zero_right] at H
    change ‖w‖ ≤ L/4 at T
    linarith only [H,T,p,h.earlier i q.le]
  obtain ⟨g,G,r⟩ := land A (show (quad c)^[k] (f u) = w from rfl) B
  obtain ⟨v,V,M,_⟩ := G.locate (v:=0) (by
    rw [dist_zero_left];change ‖w‖ ≤ L/4 at T;linarith only [T])
  have W : ‖v‖ ≤ 1/2 := by
    have D := (coord_at G V).2
    rw [M,coord,zero_sub] at D
    rw [← D,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg A.le,div_le_iff₀ A]
    change ‖w‖ ≤ L/4 at T
    linarith only [T]
  refine ⟨g v,M,?_,?_,?_⟩
  · have S := Univalent.growth G.ana G.inj (mem_ball_zero_iff.mp V)
    rw [← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos
      (sub_pos.mpr (mem_ball_zero_iff.mp V)))] at S
    have Q : (1/2:ℝ)^2 ≤ (1-‖v‖)^2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [W]) _
    rw [← r] at G₀
    linarith only [S,mul_le_mul_of_nonneg_left Q (dist_nonneg (x:=g v) (y:=g 0)),
      shift_width s p T G,mul_le_mul_of_nonneg_left W (norm_nonneg (deriv g 0)),
      dist_triangle (g v) (g 0) c,G₀]
  · intro i l
    have D := meet_value Y U F G r W h.short.le l
    rwa [z,← critical_eq] at D
  intro i l
  have D := meet_slope Y U F G r W h.short.le l
  rw [z] at D
  exact D

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
