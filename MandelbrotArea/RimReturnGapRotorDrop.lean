module

public import MandelbrotArea.RimReturnGapRotorDrift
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
# A nearly nonexpanding return at a tiny derivative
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

public structure Drop (c : ℂ) (i m : ℕ) (ε : ℝ) : Prop extends StableDrop c i m where
  ratio : ‖dyn c i‖ ≤ (1+ε)*‖dyn c m‖
  move : dist (critical m c) (critical i c) ≤ 8*‖dyn c i‖*dist (critical i c) c

public theorem descend (s : NoShort c n) (e : 0 < ε) (j : ε ≤ 1)
    (a : 16*‖dyn c n‖ ≤ ε) :
    ∃ i ≤ n, ‖dyn c i‖ ≤ ‖dyn c n‖ ∧
      dist (critical i c) c ≤ (1+(64/ε)*‖dyn c n‖)*dist (critical n c) c ∧
      ∃ m, Drop c i m ε := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,_,l,_,w,k⟩ := short_step s (a.trans j)
    rcases le_total ‖dyn c n‖ ((1+ε)*‖dyn c m‖) with b|b
    · refine ⟨n,le_rfl,le_rfl,le_mul_of_one_le_left dist_nonneg
        (le_add_of_nonneg_right (by positivity)),m,k ?_,b,w⟩
      exact b.trans (mul_le_mul_of_nonneg_right (by linarith only [j]) (norm_nonneg _))
    have H : ‖dyn c m‖ ≤ ‖dyn c n‖ :=
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [e])).trans b
    obtain ⟨i,t,u,v,Q⟩ := ih m l (s.weaken l.le) (by linarith only [H,a])
    exact ⟨i,t.trans l.le,u.trans H,v.trans (drift (norm_nonneg _) e j a b w),Q⟩

/-- A witness of a very small derivative, confined near a specified
radius. The allowance in the radius is itself small. -/
@[expose] public def Witness (c : ℂ) (i : ℕ) (L T δ : ℝ) :=
  ‖dyn c i‖ ≤ δ ∧ dist (critical i c) c ≤ (T+δ)*L^2

public lemma Witness.grow (h : Witness c n L T κ) (s : NoShort c n)
    (e : 0 < ε) (j : ε ≤ 1) (a : 16*κ ≤ ε) :
    ∃ i ≤ n, ‖dyn c i‖ ≤ κ ∧
      dist (critical i c) c ≤ (T+(1+(64/ε)*(T+1))*κ)*L^2 ∧
      ∃ m, Drop c i m ε := by
  obtain ⟨i,t,u,v,w⟩ := descend s e j (by linarith only [a,h.1])
  have k := (norm_nonneg _).trans h.1
  have J : 1+(64/ε)*‖dyn c n‖ ≤ 1+(64/ε)*κ :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h.1 (by positivity))
  refine ⟨i,t,u.trans h.1,v.trans ?_,w⟩
  apply (mul_le_mul J h.2 dist_nonneg (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
  linarith only [mul_le_mul_of_nonneg_left (show κ ≤ 1 by linarith only [a,j])
    (show 0 ≤ 64/ε*κ by positivity)]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
