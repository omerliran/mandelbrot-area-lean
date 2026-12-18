module

public import MandelbrotArea.LandingFailure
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
# Two simultaneous tests for the coverage inequality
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

public structure Sparse (c : ℂ) : Prop where
  annular : ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R ≤ r → Vanish c R
  slow_times : ∀ (K B : ℝ) (p : ℕ), ∀ᶠ q : ℕ in atTop,
    ‖dyn c q‖ ≤ K → B < ((q:ℝ)+1) * size c q^p
  slow_levels : ∀ (B : ℝ) (p : ℕ), ∀ᶠ q : ℕ in atTop,
    ∀ {U V R}, Level c q U V → (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) →
      B < (q:ℝ)*R^p
  path : Nonempty (Flat c)

public theorem sparse (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B) :
    Sparse c :=
  ⟨(alternative s).resolve_left d,rate s d,level_rate s d,flat s d⟩

public theorem failure (s : InfiniteReturns c) (h : ¬ Ample c) :
    Sparse c ∨ ∃ A, 0 < A ∧ Synchronized c A := by
  by_cases k : ∃ A, 0 < A ∧ Supply c A
  · obtain ⟨A,a,b⟩ := k
    exact .inr ⟨A,a,b.synchronized s h a⟩
  exact .inl (sparse s k)

/-- The first input can also be supplied by the return-time test,
the level test or the single-point clearance test. -/
public theorem criterion (s : InfiniteReturns c) (d : ∃ A, 0 < A ∧ Supply c A)
    (t : ∀ A : ℝ, 0 < A → ¬ Synchronized c A) : Ample c := by
  obtain ⟨A,a,b⟩ := d
  exact by_contra fun h ↦ t A a (b.synchronized s h a)

public theorem coverage (s : InfiniteReturns c) (d : ¬ Sparse c)
    (t : ∀ A : ℝ, 0 < A → ¬ Synchronized c A) : Ample c := by
  by_contra h
  obtain ⟨A,a,b⟩ := (failure s h).resolve_left d
  exact t A a b

end Landing

end
end MandelbrotArea.Periods.Ramified
