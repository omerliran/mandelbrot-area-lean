module

public import MandelbrotArea.SurgeryDoubleLocal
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
# A single weighted local sum gives contact at any selected center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}

open Crowd
variable {H : ↑components} {D : ℝ}


@[expose] public def localCharge (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  total c n (dist c (central H).val)
    (nearby c n (Crowd.width C n H) (dist c (central H).val))

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (t : period H ≤ n) (b : 1 ≤ A) (u : localCharge c C n H ≤ A*times n H) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(10^14*A)) := by
  have p := center_dist_pos s H
  have k := one_le_mul_of_one_le_of_one_le b (times_one t)
  have y := geometry s (width_four C n H) p k t rfl u
  rw [← mul_assoc (10^14:ℝ)] at y
  exact Crowd.contact s a l t (width_budget C t (by linarith only [b])) y

public theorem chart (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (t : period H ≤ n) (b : 1 ≤ A) (u : localCharge c C n H ≤ A*times n H) :
    Distortion.Chart c H (1/(4*(C*Real.exp (529*(10^14*A))))) (16*π) :=
  chart_at_center s (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (contact s a l t b u)

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ C) (b : 1 ≤ A)
    (e : ∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H ∧
      localCharge c C n H ≤ A*times n H) : Ample c := by
  have p := one_pos.trans_le a
  apply Cluster.nearest_coverage s (show 0 < C * Real.exp (529*(10^14*A)) by positivity)
  apply e.mono
  rintro n ⟨l,H,d,r⟩
  exact ⟨H,d,contact s a l d.1 b r⟩

public theorem obstruction (s : c ∉ attracting) (a : 1 ≤ C) (b : 1 ≤ A) (v : ¬Ample c) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      A*times n H < localCharge c C n H := by
  by_contra! h
  exact v (coverage s a b h)

public theorem alternative :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c C n ∧ ∃ H : ↑components, Cluster.Nearest c n H) ∧
      (Ample c ∨ ∀ A : ℝ, 1 ≤ A → ∀ᶠ n in atTop, Low c C n →
        ∀ H : ↑components, Cluster.Nearest c n H →
          A*times n H < localCharge c C n H) := by
  obtain ⟨C,a,p⟩ := frequent_low
  exact ⟨C,a,fun c u ↦ ⟨(p c u).and_eventually (Cluster.nearest_eventually c),
    or_iff_not_imp_left.mpr fun v _ t ↦ obstruction u.exceptional_mem.2 a t v⟩⟩

end Double

end
end MandelbrotArea.Periods.Surgery
