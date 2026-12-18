module

public import MandelbrotArea.ClusterScale
public import MandelbrotArea.GeometricPeriod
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
# Canonical finite data at each cutoff

Use every center of period at most n in the relevant disk for its
period. This choice automatically satisfies the comparison hypotheses.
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

@[expose] public def cutoff (n : ℕ) : Finset (↑components) :=
  (Finset.range (n+1)).biUnion Collar.block

public lemma mem_cutoff : H ∈ cutoff n ↔ period H ≤ n := by
  rw [cutoff,Finset.mem_biUnion]
  simp only [Finset.mem_range,Collar.mem_block,Nat.lt_succ_iff]
  exact ⟨fun ⟨_,w,t⟩ ↦ t.trans_le w,fun w ↦ ⟨_,w,rfl⟩⟩

public lemma nearest_eventually (c : ℂ) :
    ∀ᶠ n in atTop, ∃ H : ↑components, Nearest c n H := by
  let G := componentOf ⟨0,⟨0,rfl⟩⟩
  filter_upwards [eventually_ge_atTop (period G)] with n h
  obtain ⟨H,v,y⟩ := (cutoff n).exists_min_image (fun W ↦ dist c (central W).val)
    ⟨G,mem_cutoff.mpr h⟩
  exact ⟨H,mem_cutoff.mp v,fun J l ↦ y J (mem_cutoff.mpr l)⟩

@[expose] public def group (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  (cutoff n).filter fun G ↦ dist c (central G).val <
    16 * (((period H/period G+1:ℕ):ℝ))^2 *
      (width C n (n/period H) * dist c (central H).val)

public lemma mem_group :
    G ∈ group c C n H ↔ period G ≤ n ∧ dist c (central G).val <
      16 * (((period H/period G+1:ℕ):ℝ))^2 *
        (width C n (n/period H) * dist c (central H).val) := by
  rw [group,Finset.mem_filter,mem_cutoff]

public theorem Nearest.fit (h : Nearest c n H) (a : 1 ≤ C) (s : c ∉ attracting) :
    Fit c C n H (group c C n H) (width C n (n/period H)) (mass n (group c C n H)) := by
  have d := center_dist_pos s H
  have p := width_large a n (n/period H)
  have b : H ∈ group c C n H := by
    apply mem_group.mpr
    refine ⟨h.1,?_⟩
    rw [Nat.div_self (period_pos H)]
    norm_num
    linarith only [d,mul_lt_mul_of_pos_right p d]
  refine ⟨h.1,b,fun G v ↦ h.2 G (mem_group.mp v).1,?_,p,
    mass_budget a (Nat.div_pos h.1 (period_pos H)) (mass_one b n) le_rfl⟩
  exact fun G t w ↦ le_of_not_gt fun y ↦ t (mem_group.mpr ⟨w,y⟩)

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
