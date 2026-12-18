module

public import MandelbrotArea.ClusterMass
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
# Coverage and a necessary crowding condition for any exception

The cutoff and the orbit derivative are enough to specify the finite
sets to inspect. Distinctness of the output components is automatic.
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

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


open scoped Classical

public theorem nearest_coverage (s : c ∉ attracting) (b : 0 < B) (v :
    ∃ᶠ n in atTop, ∃ H : ↑components, Nearest c n H ∧ dist c (central H).val * jac H ≤ B) :
    Ample c := by
  apply infinite_scores (show 0 < B^2 by positivity)
  intro t
  have w := (t.eventually_all (p:=fun H n ↦ ¬Nearest c n H)).mpr (fun H _ ↦ no_fixed s H)
  obtain ⟨n,⟨H,l,h⟩,y⟩ := (v.and_eventually w).exists
  exact y H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) h 2) l

public theorem product_coverage (a : 1 ≤ C) (s : c ∉ attracting) (b : 0 < B)
    (v : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, ∃ I : Finset (↑components), ∃ L,
      Fit c C n H I L (n/period H) ∧ influence c n H (I.erase H) ≤ B^(n/period H)) :
    Ample c := by
  have y := one_pos.trans_le a
  refine nearest_coverage s (show 0 < B * C * Real.exp 1^2 by positivity) (v.mono ?_)
  rintro n ⟨h,H,I,L,u,z⟩
  exact ⟨H,u.nearest s,u.bound a s h b.le z⟩

public theorem coverage (a : 1 ≤ C) (s : c ∉ attracting) (m : ℕ)
    (v : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Nearest c n H ∧
      count c C n H ≤ m*(n/period H)) : Ample c := by
  have y := one_pos.trans_le a
  refine nearest_coverage s (show 0 < C * (2 * Real.exp 1^2)^m by positivity) (v.mono ?_)
  rintro n ⟨h,H,t,b⟩
  exact ⟨H,t,t.bound a s h b⟩

public theorem crowded (a : 1 ≤ C) (s : c ∉ attracting) (h : ¬Ample c) (m : ℕ) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Nearest c n H →
      m*(n/period H) < count c C n H := by
  by_contra! w
  exact h (coverage a s m w)

public theorem alternative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Nearest c n H) ∧
      (Ample c ∨ ∀ m : ℕ, ∀ᶠ n in atTop, Low c C n →
        ∀ H : ↑components, Nearest c n H → m*(n/period H) < count c C n H) := by
  obtain ⟨C,a,p⟩ := frequent_low
  refine ⟨C,a,fun c s ↦ ⟨(p c s).and_eventually (nearest_eventually c),?_⟩⟩
  exact or_iff_not_imp_left.mpr (fun h ↦ crowded a s.exceptional_mem.2 h)

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
