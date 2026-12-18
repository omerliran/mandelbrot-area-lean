module

public import MandelbrotArea.SpanContact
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
# An early collision is incompatible with control on the initial disk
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

namespace Control
variable (h : Control c j u)
include h

public lemma exclude (s : InfiniteReturns c) (e : (quad c)^[n] z = 0)
    (k : j < n) (w : reach c z n < R)
    (o : reach c z n ≤ u^16) (p : ‖z-c‖ < u^8)
    (a : Pull c R (n-j) f) (b : f c = (quad c)^[j] z)
    (m : ∀ t ∈ ball c (reach c z n), ‖f t-critical j c‖ ≤ u^10) :
    False := by
  have i : 0 < n := by omega
  have y : reach c z n < Ramified.radius c z n j :=
    w.trans_le (le_csSup (bounded _ _ (by omega : 0 < n-j)) ⟨f,a,b⟩)
  obtain ⟨H,l⟩ := stops s i e
  obtain ⟨r,g,x,l₀,_,d,g₀,g₁,x₀,q,t⟩ :=
    stops_contact s e i l y (by have := h.pos;positivity : 0 < u^2/4)
  have j := h.barrier a g₀ k.le (d.trans w).le (by rwa [g₁]) (d.le.trans o)
    (by rwa [g₁]) (fun _ t ↦ m _ (ball_subset_ball d.le t)) x₀
  have u₀ : ‖x-c‖ ≤ u^16 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp x₀).le.trans (d.le.trans o)
  exact t.not_ge (h.away q j.le u₀)

public lemma launch (p : 8 ≤ k) (d : ‖z‖ ≤ u^(4*k)) :
    ‖quad c z-c‖ < u^8 := by
  rw [quad,add_sub_cancel_right,norm_pow]
  have g := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [← pow_mul] at g
  refine (g.trans (h.down (by omega : 9 ≤ 4*k*2))).trans_lt ?_
  rw [show 9 = 8+1 by decide,pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos h.pos _) (by linarith only [h.small])

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
