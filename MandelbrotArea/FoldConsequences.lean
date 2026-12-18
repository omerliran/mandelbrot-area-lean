module

public import MandelbrotArea.FoldDichotomy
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Necessary behavior of all sufficiently late bounded derivative records
at parameters which fail the coverage inequality.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Cluster

public theorem mixed_coverage (o : c ∉ attracting) (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L)
    (h : 0 < A) (m q : ℕ)
    (u : ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ Gap c H δ ∧
      ‖dyn c (period H)‖ ≤ A ∧ ¬Grouped (Region c H δ L m) (ε*dist c (central H).val) q) :
    Ample c := by
  obtain ⟨N,k⟩ := alternatives p e v m q
  apply equal_coverage o N (half_pos p) h
  exact u.mono fun _ ⟨H,t,s,d,w⟩ ↦ ⟨H,t,(k o s).resolve_right w,d⟩

public theorem mixed_estimate (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L)
    (h : 0 < A) (m q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting → Gap c H δ →
      ‖dyn c (period H)‖ ≤ A → dist c (central H).val * jac H ≤ B ∨
        Grouped (Region c H δ L m) (ε*dist c (central H).val) q := by
  obtain ⟨N,k⟩ := alternatives p e v m q
  obtain ⟨B,l,j⟩ := equal_estimate N (half_pos p) h
  exact ⟨B,l,fun o g y ↦ (k o g).imp_left (fun z ↦ j o z y)⟩

public theorem mixed_records :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      (Ample c ∨ ∀ δ ε L : ℝ, 0 < δ → 0 < ε → 0 ≤ L → ∀ m q : ℕ,
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Gap c H δ →
          Grouped (Region c H δ L m) (ε*dist c (central H).val) q) := by
  obtain ⟨A,v,h⟩ := frequent_low
  refine ⟨A,v,fun c s ↦ ⟨h c s,or_iff_not_imp_left.mpr ?_⟩⟩
  intro k δ ε L p e l m q
  by_contra! b
  apply k
  exact mixed_coverage s.exceptional_mem.2 p e l (one_pos.trans_le v) m q
    (b.mono fun _ ⟨t,H,w,u,j⟩ ↦ ⟨H,w.ge,u,by rw [w]; exact t.bounded,j⟩)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
