module

public import MandelbrotArea.TwinGeometry
public import MandelbrotArea.SingleReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage with the size test removed from the inverse-branch argument

For the paired returns the scale needed for the parameter estimate can be
read off from the orbit. The remaining test compares signed inverse sums.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Rigidity.Backward Rigidity.Moving

/-- The inverse-sum test at y only uses the orbit of x = f(y) ending at zero. -/
@[expose] public def stable (c : ℂ) (i : ℕ) (y : ℂ) (B : ℝ) :=
  partialSum c (quad c y) i ≠ 0 ∧ 64 * sumCost c (quad c y) i (32*B) ≤ 1

public lemma Paired.qualifies (h : Paired c i ε L φ) (b : twinSize c i (φ 0) ≤ B)
    (v : stable c i (φ 0) B) :
    ∃ r ψ, CentralInverse c i r ψ ∧ c ≠ ψ 0 ∧ Qualified c (ψ 0) i r ∧
      4 * phaseValue c i (ψ 0) ≤ B := by
  obtain ⟨r,ψ,j,t,m,x,w⟩ := h.controls b
  unfold stable at v
  rw [m] at v
  exact ⟨_,_,j,t,⟨v.1,32*B,by linarith [twinSize_one c i (φ 0)],w,v.2⟩,x⟩

public lemma Paired.center (h : Paired c i ε L φ) (b : twinSize c i (φ 0) ≤ B)
    (v : stable c i (φ 0) B) :
    ∃ U : ↑components, period U = i+1 ∧ score c U ≤ (3*B)^2 := by
  obtain ⟨r,ψ,j,t,w,x⟩ := h.qualifies b v
  obtain ⟨U,o,l⟩ := by_inverse j t w
  exact ⟨U,o,l.trans (pow_le_pow_left₀ (by unfold phaseValue; positivity) (by linarith) _)⟩

/-- A lower bound on the forward derivative makes B independent of the return. -/
public theorem stable_coverage (e : 0 < ε) (p : 0 < L) (u : 0 < η)
    (h : ∃ᶠ i : ℕ in atTop, η ≤ ‖dyn c (i+1)‖ ∧ ∃ φ, Paired c i ε L φ ∧
      stable c i (φ 0) (cap ε L η)) : Ample c := by
  have t : 0 < cap ε L η := by unfold cap; positivity
  apply Moving.coverage t
  apply h.mono
  rintro i ⟨m,_,a,v⟩
  obtain ⟨_,_,j,x,w,g⟩ := a.qualifies (a.growth e u m) v
  exact ⟨_,_,j,x,w,by linarith⟩

public theorem no_coverage (b : ¬Ample c) (e : 0 < ε) (p : 0 < L) (u : 0 < η) :
    ∀ᶠ i : ℕ in atTop, ∀ φ, Paired c i ε L φ →
      ¬Return.Pass c i ∧ (stable c i (φ 0) (cap ε L η) → ‖dyn c (i+1)‖ < η) := by
  have m := not_frequently.mp fun t ↦ b (Return.from_returns p t)
  have j := not_frequently.mp fun t ↦ b (stable_coverage e p u t)
  filter_upwards [m,j] with i r l φ a
  exact ⟨fun t ↦ r ⟨t,a.forward e⟩,fun t ↦ lt_of_not_ge fun k ↦ l ⟨k,φ,a,t⟩⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
