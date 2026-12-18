module

public import MandelbrotArea.SurgeryCircuitFactors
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
# An outer factor of every derivative tail in a radial gap
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

@[expose] public def near (c : ℂ) (n : ℕ) (r : ℝ) :=
  (cutoff n).filter (fun V ↦ dist c (central V).val ≤ r)

public lemma mem_near :
    V ∈ near c n r ↔ period V ≤ n ∧ dist c (central V).val ≤ r := by
  rw [near,Finset.mem_filter,mem_cutoff]

public lemma near_sub (c : ℂ) (n : ℕ) (r : ℝ) :
    near c n r ⊆ cutoff n := Finset.filter_subset _ _

@[expose] public def outer (c : ℂ) (n i : ℕ) (r : ℝ) (x : ℂ) :=
  ratioBlock c n i (cutoff n \ near c n r) x * tail n i c

public lemma outer_analytic (c : ℂ) (n i : ℕ) (r : ℝ) (x : ℂ) :
    AnalyticAt ℂ (outer c n i r) x :=
  (ratio_analytic _ _ _ _ _).mul analyticAt_const

public lemma outer_base (s : c ∉ attracting) (n i : ℕ) (r : ℝ) :
    outer c n i r c = tail n i c := by rw [outer,ratio_base s,one_mul]

public lemma nonvanishing (s : c ∉ attracting) (j : i ≤ n) :
    tail n i c ≠ 0 := by
  have e : dyn c n ≠ 0 := dyn_before_return (fun i _ ↦ Distortion.noncentral s i)
  rw [tail_eq j] at e
  exact right_ne_zero_of_mul e

public lemma Gap.nonzero (g : Gap c n r) (s : c ∉ attracting) (j : i ≤ n)
    (w : x ∈ ball c (2*r)) : outer c n i r x ≠ 0 := by
  refine mul_ne_zero (ratio_nonzero s _ _ ?_) (nonvanishing s j)
  intro V h d
  obtain ⟨v,k⟩ := Finset.mem_sdiff.mp h
  have a := mem_cutoff.mp v
  have z := (g.split V a).resolve_left (fun t ↦ k (mem_near.mpr ⟨a,t⟩))
  rw [mem_ball,d,dist_comm] at w
  linarith only [w,z,g.positive]

public lemma near_lower (s : c ∉ attracting) (w : x ∈ sphere c (2*r)) (n i : ℕ) :
    1 ≤ ‖ratioBlock c n i (near c n r) x‖ := by
  rw [ratio_norm]
  apply Finset.one_le_prod₀
  intro V h
  apply one_le_pow₀
  rw [one_le_div (center_dist_pos s _)]
  linarith only [(mem_near.mp h).2,mem_sphere.mp w,
    dist_triangle_right x c (central V).val]

public lemma Gap.sphere (g : Gap c n r) (s : c ∉ attracting) (j : i ≤ n)
    (w : x ∈ sphere c (2*r)) : ‖outer c n i r x‖ ≤ ‖tail n i x‖ := by
  have e : dyn x i ≠ 0 := by
    intro d
    obtain ⟨V,rfl,l⟩ := center_of_vanishing d
    have y := g.space w V (l.trans j)
    rw [dist_self,mul_zero] at y
    exact (center_dist_pos s V).not_ge y
  rw [tail_ratio s j e,ratio_split (near_sub c n r),mul_right_comm,
    norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (near_lower s w _ _)

end Circuit

end
end MandelbrotArea.Periods.Surgery
