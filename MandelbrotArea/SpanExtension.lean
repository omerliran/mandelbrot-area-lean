module

public import MandelbrotArea.SpanInterior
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
# A larger suffix disk forces approximation throughout the intermediate disk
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

public theorem extended (s : InfiniteReturns c) (l : j+1 < n) (p : 8 ≤ k)
    (e : (quad c)^[n] z = 0) (small : ‖z‖ ≤ u^(4*k))
    (o : 2*reach c z n ≤ u^(2*(k+2)))
    (d : 0 < ε) (v : ε ≤ 1/4) (k₀ : 400 ≤ (k:ℝ)*ε)
    (a : (1+3*ε)*reach c z n < Ramified.radius c z n (j+1)) :
    ∃ f, Pull c ((1+3*ε)*reach c z n) (n-(j+1)) f ∧ f c = (quad c)^[j+1] z ∧
      ∀ t, dist t c ≤ (1+ε)*reach c z n → ‖f t - critical j c‖ ≤ u^10 := by
  have r := positive s (by omega : 0 < n) e
  have g : 0 < n-(j+1) := by omega
  obtain ⟨f,x,b⟩ := regular_of_lt s g (remains e l.le) a
  have i : closedBall c ((1+2*ε)*reach c z n) ⊆ ball c ((1+3*ε)*reach c z n) :=
    closedBall_subset_ball (by linarith only [mul_pos d r])
  refine ⟨f,x,b,fun t w ↦ transfer (f:=fun y ↦ f y - critical j c) d v k₀ h.pos h.small r
    ((x.ana.mono i).sub analyticOnNhd_const) ?_
    (fun _ t ↦ h.inner s l p e small o x (by linarith only [mul_pos d r]) b t) w⟩
  intro y m
  exact (norm_sub_le _ _).trans (by
    linarith only [pull_bound s.exceptional_mem.1 g x (i m),critical_bound s.exceptional_mem.1 j])

public theorem barrier (h₀ : Pull c R (q-j) f) (y : Pull c r q g)
    (k : j ≤ q) (l : r ≤ R) (e : f c = (quad c)^[j] (g c))
    (o : r ≤ u^16) (p : ‖g c-c‖ < u^8)
    (b : ∀ x ∈ ball c r, ‖f x-critical j c‖ ≤ u^10) (x : t ∈ ball c r) :
    ‖g t-c‖ < u^8 := by
  have a : 0 < r := dist_nonneg.trans_lt (mem_ball.mp x)
  by_contra! w
  obtain ⟨z,m,v⟩ := (convex_ball c r).isPreconnected.intermediate_value
    (mem_ball_self a) x (y.ana.continuousOn.sub continuousOn_const).norm
    (show u^8 ∈ Icc ‖g c-c‖ ‖g t-c‖ from ⟨p.le,w⟩)
  have j₀ : ‖z-c‖ ≤ u^16 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp m).le.trans o
  have d := b _ m
  rw [align h₀ y k l e m] at d
  exact (h.wall v j₀).not_ge d

end Control

end Span

end
end MandelbrotArea.Periods.Ramified
