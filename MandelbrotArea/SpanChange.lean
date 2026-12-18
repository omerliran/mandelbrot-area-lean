module

public import MandelbrotArea.SpanExclude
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
# An increase within a controlled prefix requires an increase at the first step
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

public theorem change (s : InfiniteReturns c) (l : j+1 < n) (p : 8 ≤ k)
    (e : (quad c)^[n] z = 0) (small : ‖z‖ ≤ u^(4*k))
    (o : 2*reach c z n ≤ u^(2*(k+2)))
    (d : 0 < ε) (v : ε ≤ 1/4) (k₀ : 400 ≤ (k:ℝ)*ε)
    (a : (1+3*ε)*reach c z n < Ramified.radius c z n (j+1)) :
    (1+ε)*reach c z n < Ramified.radius c z n 1 := by
  obtain ⟨f,f₀,f₁,f₂⟩ := h.extended s l p e small o d v k₀ a
  have w := positive s (by omega : 0 < n) e
  have x : (quad c)^[n-1] (quad c z) = 0 := remains e (by omega : 1 ≤ n)
  by_contra! y
  change reach c (quad c z) (n-1) ≤ _ at y
  have z₀ : reach c (quad c z) (n-1) < (1+3*ε)*reach c z n := by
    linarith only [y,mul_pos d w]
  have z₁ : reach c (quad c z) (n-1) ≤ u^16 := by
    linarith only [y,o,mul_le_mul_of_nonneg_right v w.le,w,
      h.down (by omega : 16 ≤ 2*(k+2))]
  apply h.exclude s x (by omega) z₀ z₁ (h.launch p small) (f:=f)
  · rwa [show n-1-j = n-(j+1) by omega]
  · rwa [← iterate_succ_apply]
  · exact fun t g ↦ f₂ _ ((mem_ball.mp g).le.trans y)

end Control

public theorem from_change (s : InfiniteReturns c) (p : 8 ≤ k)
    (d : 0 < ε) (v : ε ≤ 1/4) (k₀ : 400 ≤ (k:ℝ)*ε) (a : 0 < A)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (n j : ℕ) (z : ℂ) (u : ℝ), Control c j u ∧
      j+1 < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < δ ∧ ‖mulAt c z n‖ ≤ A ∧
      ‖z‖ ≤ u^(4*k) ∧ 2*reach c z n ≤ u^(2*(k+2)) ∧
      (1+3*ε)*reach c z n < Ramified.radius c z n (j+1)) :
    Ample c := by
  apply Ramified.from_change s 1 a d
  intro b w
  obtain ⟨n,j,z,u,t,l,e,m,g,y,o,r⟩ := h b w
  exact ⟨n,z,by omega,e,m,g,t.change s l p e y o d v k₀ r⟩

end Span

end
end MandelbrotArea.Periods.Ramified
