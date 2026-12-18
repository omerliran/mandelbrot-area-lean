module

public import MandelbrotArea.SpanUniversal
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
# Synchronization for prefixes growing with the return depth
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

/-- Allow a loss in the exponent depending only on the requested precision. -/
public theorem exponent_exists (d : 0 < ε) :
    ∃ δ : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1/4 ∧ 3*δ ≤ ε ∧ 8 ≤ k ∧ 400 ≤ k*δ := by
  let δ := min (ε/3) (1/4)
  have m : 0 < δ := by unfold δ; positivity
  obtain ⟨k,b⟩ := exists_nat_ge (max 8 (400/δ))
  have v : (8:ℝ) ≤ k := (le_max_left _ _).trans b
  exact ⟨δ,k,m,min_le_right _ _,by linarith only [show δ ≤ ε/3 from min_le_left _ _],
    by exact_mod_cast v,(div_le_iff₀ m).mp ((le_max_right _ _).trans b)⟩

public theorem synchronize (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) (d : 0 < ε) :
    ∃ k : ℕ, 8 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ {n j : ℕ} {z : ℂ} {u : ℝ},
      j+1 < n → (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
      Control c j u → ‖z‖ ≤ u^(4*k) → 2*reach c z n ≤ u^(2*(k+2)) →
      ∀ i ≤ j+1, Ramified.radius c z n i ≤ (1+ε)*reach c z n := by
  obtain ⟨δ,k,p,m,v,l,k₀⟩ := exponent_exists d
  obtain ⟨b,t,y⟩ := first_change s h a p
  refine ⟨k,l,b,t,?_⟩
  intro n j z u f e g r w x o i l₀
  refine (monotone_radius e s.exceptional_mem.2 l₀ f).trans ?_
  by_contra! q
  have j₀ := positive s (by omega : 0 < n) e
  have b₀ := w.change s f l e x o p m k₀
    ((mul_le_mul_of_nonneg_right (add_le_add_right v 1) j₀.le).trans_lt q)
  exact b₀.not_ge (y (by omega) g e r)

public theorem logarithmic (s : InfiniteReturns c) (h : ¬ Ample c)
    (a : 0 < A) (d : 0 < ε) :
    ∃ k : ℕ, 8 ≤ k ∧ ∃ b : ℝ, 0 < b ∧ ∀ {n j : ℕ} {z : ℂ},
      j+1 < n → (quad c)^[n] z = 0 → ‖z‖ < b → ‖mulAt c z n‖ ≤ A →
      ‖z‖*(16*8^j)^(4*k) ≤ 1 → 2*reach c z n*(16*8^j)^(2*(k+2)) ≤ 1 →
      ∀ i ≤ j+1, Ramified.radius c z n i ≤ (1+ε)*reach c z n := by
  obtain ⟨k,m,b,p,v⟩ := synchronize s h a d
  refine ⟨k,m,b,p,?_⟩
  intro n j z l e g r y o
  apply v l e g r (universal s j)
  · rwa [one_div_pow,le_div_iff₀ (by positivity)]
  rwa [one_div_pow,le_div_iff₀ (by positivity)]

end Span

end
end MandelbrotArea.Periods.Ramified
