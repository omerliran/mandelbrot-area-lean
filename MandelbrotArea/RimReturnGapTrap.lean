module

public import MandelbrotArea.RimReturnGapRoute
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
# Both types of encounter stay away from the chart origin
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

public lemma omitted (s : NoShort c i) (r : 0 < R)
    (h : ∀ z ∈ disk, (quad c)^[i] (g z) ∈ closedBall a₀ R) :
    ∃ u, u ∉ g '' disk ∧ dist u a₀ < 2*R := by
  by_contra! f
  refine s i le_rfl (disk_attracts r (by linarith only [r] : R < 2*R)
    (z:=a₀) ?_)
  intro z m
  have b : z ∈ g '' disk := by
    by_contra p
    exact (mem_ball.mp m).not_ge (f z p)
  obtain ⟨x,w,rfl⟩ := b
  exact h _ w

public lemma not_deep (a : Sheet g) (r : 0 < R) (k : R ≤ dist (g 0) a₀)
    (o : ∃ u, u ∉ g '' disk ∧ dist u a₀ < 8*R) (h : g v = a₀) :
    1/128 ≤ ‖v‖ := by
  obtain ⟨u,b,l⟩ := o
  by_contra! p
  have n := Univalent.Punctured.near a b p.le
  rw [h,dist_comm] at n
  linarith only [n,l,k,r,dist_triangle_right (g 0) u a₀]

namespace Route

public lemma omit_value (h : Route c y d i g) (s : NoShort c (i+1))
    (r : 0 < R) (b : ‖y‖ + d ≤ 2*R) :
    ∃ u, u ∉ g '' disk ∧ dist u c < 8*R^2 := by
  have p : 0 < 4*R^2 := by positivity
  rw [show 8*R^2 = 2*(4*R^2) by ring]
  apply omitted (g:=g) s p
  intro z m
  have t : ‖(quad c)^[i] (g z)‖ ≤ 2*R := by
    have w := mem_ball.mp (h.target z m)
    have e := dist_triangle ((quad c)^[i] (g z)) y 0
    rw [dist_zero_right,dist_zero_right] at e
    linarith only [b,w,e]
  rw [mem_closedBall,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans_eq (by ring)

public lemma value (h : Route c y d i g) (s : NoShort c (i+1)) (r : 0 < R)
    (b : ‖y‖ + d ≤ 2*R) (k : R^2 ≤ dist (g 0) c) (e : g v = c) :
    1/128 ≤ ‖v‖ :=
  not_deep h.sheet (sq_pos_of_pos r) k (h.omit_value s r b) e

public lemma base (h : Route c y d i g) (s : NoShort c (i+1)) (p : 0 < d)
    (l : 0 < i) (e : g v = y) : 1/128 ≤ ‖v‖ := by
  obtain ⟨u,b,q⟩ := omitted (g:=g) (s.weaken (Nat.le_succ i)) p
    (fun z m ↦ ball_subset_closedBall (h.target z m))
  exact not_deep h.sheet p (h.away 0 l)
    ⟨u,b,by linarith only [q,p]⟩ e

public lemma width (h : Route c y d i g) (s : NoShort c (i+1)) (r : 0 < R)
    (b : ‖y‖ + d ≤ 2*R) :
    ‖deriv g 0‖ ≤ 4*(dist (g 0) c+8*R^2) := by
  obtain ⟨u,l,q⟩ := h.omit_value s r b
  linarith only [h.sheet.quarter l,q,dist_triangle_right (g 0) u c]

end Route

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
