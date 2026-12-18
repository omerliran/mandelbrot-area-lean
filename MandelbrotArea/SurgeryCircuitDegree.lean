module

public import MandelbrotArea.SurgeryCircuitThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A sublevel degree alternative for infinitely renormalizable parameters
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

/-- Degree counts all critical-orbit derivative factors within the
single selected component of the parameter-plane sublevel. -/
@[expose] public def degree (c : ℂ) (n : ℕ) (B : ℝ) :=
  mass n (Barrier.roots c n B)

public theorem contact (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n)
    (u : degree c n (threshold C m n) ≤ m) :
    dist c (central H).val * jac H ≤ cap (premium C m) C m :=
  radial_contact_budget s h a l (threshold_one a m n) (premium_one a m)
    (threshold_budget a m n) u (threshold_lt a l m)

public theorem chart (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n)
    (u : degree c n (threshold C m n) ≤ m) :
    Distortion.Chart c H (1/(4*cap (premium C m) C m)) (16*π) :=
  chart_at_center s (cap_pos a _ m) (contact s h a l u)

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ C)
    (v : ∃ᶠ n in atTop, Low c C n ∧ degree c n (threshold C m n) ≤ m) :
    Ample c := by
  apply nearest_coverage s (cap_pos a (premium C m) m)
  apply (v.and_eventually (nearest_eventually c)).mono
  rintro n ⟨⟨l,u⟩,H,h⟩
  exact ⟨H,h,contact s h a l u⟩

public theorem obstruction (s : c ∉ attracting) (f : ¬Ample c) (a : 1 ≤ C) (m : ℕ) :
    ∀ᶠ n in atTop, Low c C n → m < degree c n (threshold C m n) := by
  by_contra! y
  exact f (coverage s a y)

public theorem alternative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n) ∧
      (Ample c ∨ ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n →
        m < degree c n (threshold C m n)) := by
  obtain ⟨C,a,p⟩ := frequent_low
  exact ⟨C,a,fun c u ↦ ⟨p c u,or_iff_not_imp_left.mpr
    (fun h ↦ obstruction u.exceptional_mem.2 h a)⟩⟩

end Circuit

end
end MandelbrotArea.Periods.Surgery
