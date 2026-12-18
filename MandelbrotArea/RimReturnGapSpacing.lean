module

public import MandelbrotArea.RimReturnGapMatched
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
# Uniform separation at all precritical depths up to a guided return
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

namespace Guided

public lemma root_value (h : Guided c n k L η)
    (l : 0 < i) (p : i ≤ n) (e : (quad c)^[i] x = 0) :
    L ≤ 2 * ‖x‖ := by
  cases i with
  | zero => omega
  | succ i =>
    rw [iterate_succ_apply] at e
    have D := h.safe (show i < n by omega) e
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at D
    exact le_of_sq_le_sq (by linarith only [D]) (by positivity)

public lemma inverse (h : Guided c n k L η)
    (p : i ≤ k+1) (e : (quad c)^[i] x = 0) :
    Backward.Inverse c 0 x i (L/2) := by
  have a := h.pos
  apply land (by positivity) e
  intro j l
  rw [dist_zero_right]
  exact (div_le_self a.le (by norm_num)).trans (h.earlier j (by omega))

public lemma avoids (h : Guided c n k L η)
    (Q : Expansion.Pullback c 0 i (L/2) f) (o : f 0 = x)
    (p : j ≤ n) (e : (quad c)^[j] y = 0) (a : x ≠ y) :
    y ∉ f '' disk := by
  rintro ⟨v,V,rfl⟩
  rcases lt_trichotomy j i with l|rfl|l
  · have H := Backward.through Q (Nat.sub_le i j)
    rw [show i-(i-j)=j by omega] at H
    exact Backward.omit_origin H (Nat.sub_pos_of_lt l) ⟨v,V,e⟩
  · have J := (coord_at Q V).2
    rw [e,coord,sub_self,zero_div] at J
    exact a (o.symm.trans (congrArg f J))
  have I : (quad c)^[j-i] ((quad c)^[i] (f v)) = 0 := by
    rw [← iterate_add_apply,Nat.sub_add_cancel l.le,e]
  have T := h.root_value (Nat.sub_pos_of_lt l) (by omega) I
  have U := mem_ball_zero_iff.mp (coord_at Q V).1
  linarith only [T,U]

/-- A derivative estimate against every other precritical point,
including all higher depths through the original record. -/
public theorem spacing (h : Guided c n k L η)
    (p : i ≤ k+1) (e : (quad c)^[i] x = 0)
    (q : j ≤ n) (u : (quad c)^[j] y = 0) (a : x ≠ y) :
    L ≤ 8*‖mulAt c x i‖ * dist x y := by
  obtain ⟨f,Q,o⟩ := h.inverse p e
  have B := (show Sheet f from ⟨Q.ana,Q.inj⟩).quarter (h.avoids Q o q u a)
  have D := Q.slope origin
  rw [o] at B D
  linarith only [D,mul_le_mul_of_nonneg_left B (norm_nonneg (mulAt c x i))]

public theorem floor (h : Guided c n k L η)
    (p : i ≤ k+1) (l : 0 < i) (e : (quad c)^[i] x = 0) :
    L ≤ 8*‖mulAt c x i‖ * ‖x‖ := by
  have a : x ≠ 0 := by
    rintro rfl
    have J := h.root_value l (p.trans h.short) e
    rw [norm_zero,mul_zero] at J
    exact h.pos.not_ge J
  simpa only [dist_zero_right] using h.spacing p e (Nat.zero_le n)
    (show (quad c)^[0] 0 = 0 from rfl) a

end Guided

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
