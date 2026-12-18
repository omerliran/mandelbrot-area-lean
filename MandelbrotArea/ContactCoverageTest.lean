module

public import MandelbrotArea.ContactBunch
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
A base-orbit depth test for coverage with no bound on the number of centers required.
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

open Cluster

public theorem estimate (p : 0 < δ) (s : 0 < A) :
    ∃ K C : ℝ, 1 ≤ K ∧ 0 < C ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      Gap c H δ → Deep c (period H-1) K → ‖dyn c (period H)‖ ≤ A →
      dist c (central H).val * jac H ≤ C := by
  obtain ⟨K,e,q,h⟩ := bunch p
  obtain ⟨C,t,k⟩ := equal_estimate q (half_pos p) s
  exact ⟨K,C,e,t,fun u v w ↦ k u (h u v w)⟩

public theorem coverage (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → 0 < A →
      (∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
        Gap c H δ ∧ Deep c (period H-1) K ∧ ‖dyn c (period H)‖ ≤ A) → Ample c := by
  obtain ⟨K,e,q,h⟩ := bunch p
  refine ⟨K,e,?_⟩
  intro c A u v w
  apply equal_coverage u q (half_pos p) v
  exact w.mono (fun _ ⟨H,l,x,y,z⟩ ↦ ⟨H,l,h u x y,z⟩)

public theorem necessary (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → ¬Ample c → 0 < A →
      ∀ᶠ n in atTop, ‖dyn c n‖ ≤ A → Deep c (n-1) K →
        ∀ H : ↑components, period H = n → ¬Gap c H δ := by
  obtain ⟨K,e,w⟩ := coverage p
  refine ⟨K,e,?_⟩
  intro c A u k l
  by_contra! z
  exact k (w u l (z.mono (fun n ⟨v,y,H,t,b⟩ ↦ ⟨H,t.ge,b,by rwa [t],by rwa [t]⟩)))

public theorem low_alternative (p : 0 < δ) :
    ∃ A K : ℝ, 1 ≤ A ∧ 1 ≤ K ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      (Ample c ∨ ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n →
        Gap c H δ → ∃ i < n-1, ‖critical i c‖ < K * ‖critical (n-1) c‖) := by
  obtain ⟨A,v,h⟩ := frequent_low
  obtain ⟨K,k,w⟩ := necessary p
  refine ⟨A,K,v,k,fun c s ↦ ⟨h c s,or_iff_not_imp_left.mpr ?_⟩⟩
  intro y
  filter_upwards [w s.exceptional_mem.2 y (one_pos.trans_le v)] with n e
  intro u H z g
  by_contra! t
  exact e u.bounded t H z g

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
