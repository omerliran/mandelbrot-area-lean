module

public import MandelbrotArea.SpanExtension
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
# Near a contact the earlier orbit must enter any prescribed neighborhood of zero
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y v w t : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

namespace Span
variable {i₀ j₀ m l k : ℕ} {u η δ θ τ ρ σ : ℝ}

public lemma close_at (h : Pull c R q f) (l : dist c a = r)
    (d : 0 < r) (s : r < R) (e : f a = a) (p : 0 < δ) :
    ∃ x ∈ ball c r, ‖f x-x‖ < δ := by
  have y : a ∈ ball c R := mem_ball.mpr (by rwa [dist_comm,l])
  have v : a ∈ closure (ball c r) := by
    rw [closure_ball c d.ne',mem_closedBall,dist_comm,l]
  have b := ((h.ana a y).continuousAt.sub continuousAt_id).norm
  exact ((mem_closure_iff_frequently.mp v).and_eventually
    (b.eventually_lt_const (by simpa [e] using p))).exists

public lemma stops_contact (s : InfiniteReturns c) (e : (quad c)^[n] z = 0)
    (p : 0 < n) (t : Stops c z n H)
    (w : reach c z n < Ramified.radius c z n j) (m : 0 < δ) :
    ∃ R g x i, 0 < R ∧ R < reach c z n ∧ Pull c R n g ∧ g c = z ∧
      x ∈ ball c R ∧ i < j ∧ ‖(quad x)^[i] (g x)‖ < δ := by
  obtain ⟨S,b,q,f,u,l,r,v,d,a,h⟩ := t.data
  have y : b ≤ j := by
    by_contra! l
    have g := t.inherit s e (by omega : j+period H ≤ n)
    exact w.ne (t.dist_eq.symm.trans g.dist_eq)
  obtain ⟨x,w,o⟩ := close_at d t.dist_eq (positive s p e) u h (pow_pos m 2)
  obtain ⟨R,j₀,j₁⟩ := exists_between (mem_ball.mp w)
  obtain ⟨g,g₀,g₁⟩ := regular_of_lt s p e j₁
  have i := mem_ball.mpr j₀
  have b₀ : b-1 < j := by omega
  refine ⟨R,g,x,b-1,dist_nonneg.trans_lt j₀,j₁,g₀,g₁,i,b₀,?_⟩
  have b₁ := align (i:=b) (n:=n) (f:=f) (R:=S) (by rwa [show n-b = q by omega]) g₀
    (by omega) (j₁.trans u).le (by rwa [g₁]) i
  rw [b₁,show b=b-1+1 by omega,iterate_succ_apply',quad,add_sub_cancel_right,norm_pow] at o
  exact lt_of_pow_lt_pow_left₀ 2 m.le o

end Span

end
end MandelbrotArea.Periods.Ramified
