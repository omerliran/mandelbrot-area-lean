module

public import MandelbrotArea.SpanTransfer
public import MandelbrotArea.SpanHalf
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
# Identifying a suffix with the continued orbit and controlling it on a smaller disk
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

public theorem align (h : Pull c R (n-i) f) (a : Pull c r n g)
    (b : i ≤ n) (m : r ≤ R)
    (e : f c = (quad c)^[i] (g c)) (y : t ∈ ball c r) :
    f t = (quad t)^[i] (g t) := by
  have v := Rigidity.marks a b
  have p : 0 < r := dist_nonneg.trans_lt (mem_ball.mp y)
  exact Route.identify (β:=id) (convex_ball c r).isPreconnected continuousOn_id
    v.ana.continuousOn (fun _ a ↦ ball_subset_ball m a) h
    (fun _ a ↦ v.ends _ a) (mem_ball_self p) e _ y

namespace Control
variable (h : Control c j u)
include h

public lemma start (p : 8 ≤ k) (v : ‖x‖ ≤ u^(k+2)) (d : ‖t-c‖ ≤ u^(2*(k+2))) :
    ‖quad t x - c‖ ≤ u^(k+2) := by
  rw [quad,add_sub_assoc]
  apply (norm_add_le _ _).trans
  rw [norm_pow]
  have y := pow_le_pow_left₀ (norm_nonneg _) v 2
  rw [← pow_mul,mul_comm (k+2)] at y
  have a := h.down (show k+2+1 ≤ 2*(k+2) by omega)
  rw [pow_succ] at a
  linarith only [y,d,a,mul_le_mul_of_nonneg_left h.small (pow_nonneg h.pos.le (k+2)),
    pow_pos h.pos (k+2)]

public theorem inner (s : InfiniteReturns c) (l : j+1 < n) (p : 8 ≤ k)
    (e : (quad c)^[n] z = 0) (d : ‖z‖ ≤ u^(4*k))
    (o : 2*reach c z n ≤ u^(2*(k+2))) (v : Pull c R (n-(j+1)) f)
    (m : reach c z n ≤ R) (a : f c = (quad c)^[j+1] z)
    (b : t ∈ closedBall c (reach c z n/4)) : ‖f t - critical j c‖ ≤ u^k := by
  have i : 0 < n := by omega
  have y := positive s i e
  obtain ⟨g,g₀,g₁⟩ := regular_of_lt s i e (half_lt_self y)
  have x := mem_closedBall.mp b
  have w := half s.exceptional_mem.1 i g₀ (half_pos y) h.pos h.small p
    (by rwa [g₁]) (x := t) (by linarith)
  have q : ‖t-c‖ ≤ u^(2*(k+2)) := by rw [← dist_eq_norm]; linarith only [x,y,o]
  rw [align v g₀ l.le (by linarith) (by rwa [g₁]) (mem_ball.mpr (by linarith : dist t c < reach c z n/2)),
    iterate_succ_apply]
  exact h.tiny p (h.start p w q) q

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
