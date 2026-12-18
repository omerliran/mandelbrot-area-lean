module

public import MandelbrotArea.RimReturnGapOpening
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
# Descent at a small spatial derivative with bounded drift toward an earlier return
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

public lemma short_radius (s : NoShort c n) (a : 16*‖dyn c n‖ ≤ 1)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c) :
    ‖deriv f 0‖ ≤ 8*dist (critical n c) c := by
  have W := Visits.radius_le (s n le_rfl) Y one_pos le_rfl
  rw [z,dist_comm] at W
  linarith only [W,chart_size Y z,mul_le_mul_of_nonneg_right a (norm_nonneg (deriv f 0)),
    norm_nonneg (deriv f 0)]

public lemma drift (p : 0 ≤ A) (q : 0 ≤ B) (a : 16*A ≤ 1)
    (v : 2*B ≤ A) (k : dist x y ≤ 8*A*dist y c) :
    (1+32*B)*dist x c ≤ (1+32*A)*dist y c := by
  have U : dist x c ≤ (1+8*A)*dist y c := by
    linarith only [k,dist_triangle x y c]
  have V : (1+32*B)*(1+8*A) ≤ 1+32*A := by
    linarith only [p,v,mul_le_mul_of_nonneg_right v p,mul_le_mul_of_nonneg_right a p]
  exact (mul_le_mul_of_nonneg_left U (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right V dist_nonneg)

public structure StableDrop (c : ℂ) (n m : ℕ) : Prop where
  pos : 0 < m
  short : m < n
  gain : ‖dyn c n‖ ≤ 2 * ‖dyn c m‖
  cap : ‖dyn c m‖ ≤ 8 * ‖dyn c n‖
  marks : ∃ R f g v, Expansion.Pullback c (critical n c) m R g ∧
    g 0 = critical (n-m) c ∧ v ∈ disk ∧ g v = c ∧
    Expansion.Pullback c (critical n c) n (R*‖v‖) f ∧ f 0 = c

/-- Even if the given derivative is far above the previous minimum,
one can find an actual obstruction with two comparable derivatives. -/
public theorem descent (s : NoShort c n) (a : 16*‖dyn c n‖ ≤ 1) :
    ∃ i ≤ n, 16*‖dyn c i‖ ≤ 1 ∧ ‖dyn c i‖ ≤ ‖dyn c n‖ ∧
    (1+32*‖dyn c i‖)*dist (critical i c) c ≤
      (1+32*‖dyn c n‖)*dist (critical n c) c ∧
    ∃ m, StableDrop c i m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have i : 0 < n := by
      by_contra! k
      rw [Nat.eq_zero_of_le_zero k] at a
      norm_num [dyn,mulAt,orbit] at a
    let R := 4*‖c‖*‖dyn c n‖+1
    have p₀ : 0 < R := by unfold R; positivity
    have F : ¬ Backward.Inverse c (critical n c) c n R := by
      intro Q
      have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
      linarith only [Z]
    obtain ⟨m,l,D,f,g,v,_,Q,w,q,e,Y,z⟩ := obstruction s p₀ F
    have U := stop_distance Q q e
    have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
      have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [U];simp)
      norm_num at W
      exact W
    have J : 0 < m := by
      by_contra! k
      rw [Nat.eq_zero_of_le_zero k] at N
      have B : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]
      linarith only [a,N,B]
    rcases le_total ‖dyn c n‖ (2*‖dyn c m‖) with b|b
    · exact ⟨n,le_rfl,a,le_rfl,le_rfl,m,J,l,b,N,D,f,g,v,Q,w,q,e,Y,z⟩
    have H : ‖dyn c m‖ ≤ ‖dyn c n‖ := by linarith only [b,norm_nonneg (dyn c m)]
    have W : dist (critical m c) (critical n c) ≤ 8*‖dyn c n‖*dist (critical n c) c := by
      rw [U,← chart_size Y z]
      linarith only [mul_le_mul_of_nonneg_left (short_radius s a Y z) (norm_nonneg (dyn c n))]
    obtain ⟨j,t,h,r,u,P⟩ := ih m l (s.weaken l.le) (by linarith only [H,a])
    exact ⟨j,t.trans l.le,h,r.trans H,
      u.trans (drift (norm_nonneg _) (norm_nonneg _) a b W),P⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
