module

public import MandelbrotArea.FoldRanges
public import MandelbrotArea.FoldConsequences
public import MandelbrotArea.SampleCoverage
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
# Simultaneous exclusions near arbitrarily late returns

If coverage fails, every late bounded-derivative return with a fixed
relative gain in the nearest-center distance produces a group of
centers, each with many exceptional steps at separated scales.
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

open Preimages

open Cluster

public theorem many_estimate (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L)
    (h : 0 < A) (m q k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting → Gap c H δ →
      ‖dyn c (period H)‖ ≤ A → dist c (central H).val * jac H ≤ B ∨
        Grouped (Concentrated c H δ L m k) (ε*dist c (central H).val) q := by
  obtain ⟨N,u⟩ := simultaneous p e v m q k
  obtain ⟨B,l,j⟩ := equal_estimate N (half_pos p) h
  exact ⟨B,l,fun o g y ↦ (u o g).imp_left (fun z ↦ j o z y)⟩

public theorem many_coverage (o : c ∉ attracting) (p : 0 < δ) (e : 0 < ε) (v : 0 ≤ L)
    (h : 0 < A) (m q k : ℕ)
    (u : ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ Gap c H δ ∧
      ‖dyn c (period H)‖ ≤ A ∧ ¬Grouped (Concentrated c H δ L m k)
        (ε*dist c (central H).val) q) :
    Ample c := by
  obtain ⟨N,t⟩ := simultaneous p e v m q k
  apply equal_coverage o N (half_pos p) h
  exact u.mono fun _ ⟨H,z,s,d,w⟩ ↦ ⟨H,z,(t o s).resolve_right w,d⟩

public theorem at_gains (o : c ∉ attracting) (y : ¬Ample c) (p : 0 < δ) (e : 0 < ε)
    (v : 0 ≤ L) (h : 0 < A) (m q k : ℕ) :
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
      Grouped (Concentrated c (closest c n) δ L m k) (ε*proximity c n) q := by
  by_contra! t
  apply y (many_coverage o p e v h m q k ?_)
  apply t.mono
  rintro n ⟨a,l,d⟩
  obtain ⟨j,g⟩ := gap_at_gain o (p.trans_le l)
  exact ⟨closest c n,by omega,g.weaken l,by rwa [j],d⟩

public theorem many_records :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      (Ample c ∨ ∀ δ ε L : ℝ, 0 < δ → 0 < ε → 0 ≤ L → ∀ m q k : ℕ,
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Gap c H δ →
          Grouped (Concentrated c H δ L m k) (ε*dist c (central H).val) q) := by
  obtain ⟨A,v,h⟩ := frequent_low
  refine ⟨A,v,fun c s ↦ ⟨h c s,or_iff_not_imp_left.mpr ?_⟩⟩
  intro z δ ε L p e l m q k
  by_contra! b
  apply z
  exact many_coverage s.exceptional_mem.2 p e l (one_pos.trans_le v) m q k
    (b.mono fun _ ⟨t,H,w,u,j⟩ ↦ ⟨H,w.ge,u,by rw [w]; exact t.bounded,j⟩)

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
