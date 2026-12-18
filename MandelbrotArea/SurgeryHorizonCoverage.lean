module

public import MandelbrotArea.SurgeryHorizonProfile
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Area coverage if a local logarithmic test recurs at derivative records
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}
open Crowd
variable {H : ↑components} {D : ℝ}

public theorem Profile.contact (d : Profile c C A n H) (u : c ∉ attracting) (a : 1 ≤ C)
    (b : 1 ≤ A) (l : Low c C n) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(6002*(2*A))) := by
  have y := d.nearest.1
  have k := width_budget C y (show 1 ≤ 2*A by linarith only [b])
  have r := one_pos.trans_le b
  exact Horizon.contact u a l y (k.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (by positivity) (times_nonneg _ _)))) (d.local_test u b)

public theorem coverage (u : c ∉ attracting) (a : 1 ≤ C) (b : 1 ≤ A)
    (e : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Profile c C A n H) : Ample c := by
  have p := one_pos.trans_le a
  apply Cluster.nearest_coverage u (show 0 < C * Real.exp (529*(6002*(2*A))) by positivity)
  apply e.mono
  rintro n ⟨l,H,d⟩
  exact ⟨H,d.nearest,d.contact u a b l⟩

public theorem obstruction (u : c ∉ attracting) (a : 1 ≤ C) (b : 1 ≤ A) (v : ¬ Ample c) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      A*times n H < total c n (dist c (central H).val)
        (Circuit.near c n (2*radius c C n H)) ∨
      ∃ V : ↑components, dist c (central V).val ≤ 200000001*radius c C n H ∧
        A*(period V:ℝ) < period H := by
  have t : ∀ᶠ n in atTop, ¬(Low c C n ∧ ∃ H : ↑components, Profile c C A n H) := by
    by_contra! h
    exact v (coverage u a b h)
  filter_upwards [t] with n e l H h
  by_contra! j
  exact e ⟨l,H,h,j.1,j.2⟩

public theorem alternative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H) ∧
      (Ample c ∨ ∀ A : ℝ, 1 ≤ A → ∀ᶠ n in atTop, Low c C n →
        ∀ H : ↑components, Cluster.Nearest c n H →
          A*times n H < total c n (dist c (central H).val)
            (Circuit.near c n (2*radius c C n H)) ∨
          ∃ V : ↑components, dist c (central V).val ≤ 200000001*radius c C n H ∧
            A*(period V:ℝ) < period H) := by
  obtain ⟨C,a,p⟩ := frequent_low
  exact ⟨C,a,fun c u ↦ ⟨(p c u).and_eventually (Cluster.nearest_eventually c),
    or_iff_not_imp_left.mpr fun v _ t ↦ obstruction u.exceptional_mem.2 a t v⟩⟩

end Horizon

end
end MandelbrotArea.Periods.Surgery
