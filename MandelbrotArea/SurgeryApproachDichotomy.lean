module

public import MandelbrotArea.SurgeryApproachShrink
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
# Arbitrarily severe exterior contacts if coverage fails at bounded profiles
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

open Crowd

public lemma Encounter.contact (s : c ∉ attracting) (u : Encounter c G K) :
    dist c (central G).val * jac G ≤ 2*Real.exp K := by
  obtain ⟨z,v,k,h⟩ := u.witness
  have y := Approach.contact s G v k (A:=Real.exp K/8) (by linarith only [h])
  linarith only [y]

public lemma eventually_far (u : InfiniteReturns c) (a : 1 ≤ C) (v : 1 ≤ A)
    (f : ¬Ample c) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Profile c C A n H →
      ∀ G : ↑components, Passage c n (dist c (central H).val)
        (Crowd.width C n H) (A*times n H) G → ¬ Encounter c G K := by
  have b : {G | score c G ≤ (2*Real.exp K)^2}.Finite := by
    by_contra t
    exact f (infinite_scores (by positivity) t)
  filter_upwards [(b.eventually_all (p:=fun G n ↦ ∀ H : ↑components, Profile c C A n H →
      ¬ Passage c n (dist c (central H).val) (Crowd.width C n H) (A*times n H) G)).mpr
        (fun G _ ↦ no_fixed u a v G)] with n y H k G w t
  exact y G (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos G).le)
    (t.contact u.exceptional_mem.2) 2) H k w

public theorem dichotomy (u : InfiniteReturns c) (a : 1 ≤ C) (v : 1 ≤ A)
    (f : ¬Ample c) (K : ℝ) :
    ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Profile c C A n H →
      ∃ G : ↑components, Passage c n (dist c (central H).val)
        (Crowd.width C n H) (A*times n H) G ∧
        Real.exp K * (Crowd.width C n H*A*period G) < 2*(period H:ℝ) := by
  have s := u.exceptional_mem.2
  have p := one_pos.trans_le a
  have b : ∀ᶠ n in atTop, Low c C n → ∀ H : ↑components, Cluster.Nearest c n H →
      C * Real.exp (529*A) < dist c (central H).val * jac H := by
    by_contra! t
    exact f (Cluster.nearest_coverage s (by positivity) (t.mono
      (fun _ e ↦ e.2)))
  filter_upwards [b,eventually_far u a v f (2*K)] with n y h l H m
  obtain ⟨G,w⟩ := (alternative s a l m.nearest.1 v m.cost).resolve_left (y l H m.nearest).not_ge
  refine ⟨G,w,lt_of_not_ge (fun t ↦ h H m G w ?_)⟩
  exact w.period_cost m.nearest.1 (lt_of_lt_of_le (by norm_num) (width_four _ _ _))
    (one_pos.trans_le v) (center_dist_pos s H) t

end Approach

end
end MandelbrotArea.Periods.Surgery
