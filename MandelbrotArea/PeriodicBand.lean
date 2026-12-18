module

public import MandelbrotArea.PeriodicDisks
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disjoint potential bands for all iteration times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public structure Band (c : ℂ) (a b : ℝ) : Prop where
  positive : 0 < a
  inner : b < 1
  gap : b^2 ≤ a

@[expose] public def layerAt (c : ℂ) (a b : ℝ) (n : ℕ) :=
  {z | value c (point c z n) ∈ Ioo a b}

namespace Band
variable (h : Band c a₀ b)
include h

public lemma bounded (n : ℕ) : layerAt c a₀ b n ⊆ {z | a₀ ≤ value c z} := by
  intro z u
  have p := u.1
  rw [value_iter] at p
  have _ := h.positive
  exact p.le.trans (pow_le_of_le_one (value_pos _ _).le (value_le _ _) (by positivity))

public lemma disjoint (v : i < n) : Disjoint (layerAt c a₀ b i) (layerAt c a₀ b n) := by
  apply Set.disjoint_left.mpr
  intro z u w
  have g := w.1
  have t := value_pos c (point c z i)
  rw [show point c z n = point c (point c z i) (n-i) by rw [point,point,point,
    ← iterate_add_apply,Nat.sub_add_cancel v.le], value_iter] at g
  have k : 2 ≤ 2^(n-i) := le_self_pow₀ (by decide) (Nat.sub_pos_of_lt v).ne'
  have d := pow_le_pow_of_le_one t.le (value_le _ _) k
  exact g.not_ge (d.trans ((pow_le_pow_left₀ t.le u.2.le 2).trans h.gap))

public lemma finite (n : ℕ) : volume (layerAt c a₀ b n) ≠ ⊤ :=
  (measure_mono (h.bounded n)).trans_lt (value_compact c h.positive).measure_lt_top |>.ne

public theorem area_series :
    Summable (fun n ↦ volume.real (layerAt c a₀ b n)) := by
  have o (n) : MeasurableSet (layerAt c a₀ b n) :=
    measurableSet_Ioo.preimage ((value_cont c).comp
      (show Continuous (fun z ↦ point c z n) from (entire c n).continuous)).measurable
  refine summable_of_sum_range_le (fun _ ↦ measureReal_nonneg)
    (c:=volume.real {z | a₀ ≤ value c z}) ?_
  intro n
  have t : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint (layerAt c a₀ b) := by
    intro i _ j _ v
    exact (lt_or_gt_of_ne v).elim h.disjoint fun u ↦ (h.disjoint u).symm
  rw [← measureReal_biUnion_finset t (fun i _ ↦ o i) (fun i _ ↦ h.finite i)]
  exact measureReal_mono (iUnion₂_subset fun _ _ ↦ h.bounded _)
    (value_compact c h.positive).measure_lt_top.ne

end Band

public lemma band_at (s : c ∈ M) (u : z ∉ body c) :
    ∃ a b, Band c a b ∧ ∀ᶠ x in 𝓝 z, value c x ∈ Ioo a b := by
  have p := value_pos c z
  have h := lt_of_le_of_ne (value_le c z) (mt (body_iff s).mpr u)
  obtain ⟨a,t,k⟩ := exists_between (show value c z ^ 2 < value c z by nlinarith)
  have e : ∀ᶠ x : ℝ in 𝓝 (value c z), x^2 < a ∧ x < 1 :=
    ((continuousAt_id.pow 2).eventually (gt_mem_nhds t)).and (gt_mem_nhds h)
  obtain ⟨b,⟨l,w⟩,d⟩ := ((e.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s:=Ioi (value c z)))).exists
  exact ⟨a,b,⟨lt_of_le_of_lt (sq_nonneg _) t,w,l.le⟩,
    (value_cont c).continuousAt.eventually (Ioo_mem_nhds k d)⟩

end
end MandelbrotArea.Periods.Susceptibility
