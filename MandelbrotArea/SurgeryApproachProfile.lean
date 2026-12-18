module

public import MandelbrotArea.SurgeryApproachRepulsion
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
# Any bounded local influence at a nearest center escapes fixed periods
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

@[expose] public def radius (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  Crowd.width C n H * dist c (central H).val

public structure Profile (c : ℂ) (C A : ℝ) (n : ℕ) (H : ↑components) : Prop where
  nearest : Cluster.Nearest c n H
  cost : Crowd.total c n (dist c (central H).val) (Crowd.window c C n H) ≤ A*times n H

public lemma Profile.count (u : Profile c C A n H) (s : c ∉ attracting)
    (h : G ∈ Crowd.window c C n H) :
    times n G ≤ (1+2*Crowd.width C n H) * (A*times n H) := by
  have y := (Circuit.mem_near.mp h).2
  rw [← mul_assoc] at y
  have k := width_four C n H
  exact (times_le (n:=n) s (center_dist_pos s H) y).trans
    (mul_le_mul_of_nonneg_left ((charge_le dist_nonneg h).trans u.cost)
      (by linarith only [k]))

public lemma nearest_late (s : c ∉ attracting) (B : ℝ) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → B < period H := by
  obtain ⟨m,h⟩ := exists_nat_gt B
  filter_upwards [(eventually_all_finset (Cluster.cutoff m)
    (p:=fun H n ↦ ¬ Cluster.Nearest c n H)).mpr
    (fun H _ ↦ Cluster.no_fixed s H)] with n w H y
  have p : m < period H := lt_of_not_ge (fun t ↦ w H (Cluster.mem_cutoff.mpr t) y)
  exact h.trans (by exact_mod_cast p)

public theorem exclude (s : c ∉ attracting) (a : 1 ≤ C) (u : 1 ≤ A) (G : ↑components) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Profile c C A n H →
      2*radius c C n H < dist c (central G).val := by
  have p : 0 < (period G:ℝ) := by exact_mod_cast period_pos G
  have q := one_pos.trans_le u
  have r := one_pos.trans_le a
  filter_upwards [nearest_late s (18*A*period G),eventually_ge_atTop (period G),
    Barrier.log_limit (show 0 < 12*A*period G by positivity) (by norm_num : (0:ℝ) < 3) C]
    with n e m k H h
  by_contra! d
  have y := h.count s (G:=G) (Circuit.mem_near.mpr ⟨m,d⟩)
  have w := period_lower m
  have t := one_pos.trans_le (times_one h.nearest.1)
  rcases le_total (Real.log (((n:ℝ)+1)^3*C) / times n H) 4 with l|l
  · rw [Crowd.width,max_eq_left l] at y
    linarith only [w,mul_le_mul_of_nonneg_right y p.le,
      mul_lt_mul_of_pos_left (e H h.nearest) t,period_upper n H]
  have b := width_four C n H
  have z : Crowd.width C n H * times n H = Real.log C + 3*Real.log (n+1:ℝ) := by
    rw [Crowd.width,max_eq_right l,div_mul_cancel₀ _ t.ne',Real.log_mul (by positivity) r.ne',
      Real.log_pow]
    push_cast
    ring
  have f := mul_le_mul_of_nonneg_right (show 1+2*Crowd.width C n H ≤ 3*Crowd.width C n H
    by linarith only [b]) (mul_nonneg q.le t.le)
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast (period_pos G).trans_le m
  rw [← z] at k
  linarith only [w,g,k,mul_le_mul_of_nonneg_right (y.trans f) p.le]

end Approach

end
end MandelbrotArea.Periods.Surgery
