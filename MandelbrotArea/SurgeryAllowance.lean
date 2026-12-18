module

public import MandelbrotArea.SurgeryReflected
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
# An integrated allowance on a seam crossing the unit circle
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Run

variable (p : Run c R τ L)

/-- A source on either side of the circle is charged to the actual
inverse orbit, using the same reflected coordinate on the seam. -/
@[expose] public def allowance (B A : ℝ) :=
  p.cuts.charge c R τ B (fun j z ↦ A * (p.patch j).indicator (fun _ ↦ 1) z)

public lemma patch_estimate (r : ℝ) (u : Budget C) (l : limit C ≤ L)
    (t : j ∈ p.cuts.indices) (a : 0 ≤ A) :
    Estimate r (fun z ↦ A * (p.patch j).indicator (fun _ ↦ 1) z)
      ((A*(108*π))*(p.cuts.data j).margin^2) := by
  rw [mul_assoc A]
  exact (Estimate.patch r (Mirror.both_open (p.active_open j)).measurableSet
    (measure_ne_top_of_subset (Mirror.both_small (p.active_rim u l t)) measure_ball_lt_top.ne)
    (p.patch_area u l t)).mul a

public theorem allowance_integral (r : ℝ) (u : Budget C) (l : limit C ≤ L)
    (e : 0 ≤ B) (a : 0 ≤ A) :
    Estimate r (p.allowance B A)
      (16*π*B + (A*(108*π)) * (512*(C+1048576))) :=
  p.history.integrate p.first.pos p.first.rate u e (by positivity)
    (fun _ m ↦ p.patch_estimate r u l m a)

public lemma allowance_floor (x : ℂ) (B : ℝ) (a : 0 ≤ A) : B ≤ p.allowance B A x := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (price_nonneg p.first.pos p.first.rate)
    (mul_nonneg a (indicator_nonneg (fun _ _ ↦ zero_le_one) _))

public lemma allowance_large (m : j ∈ p.cuts.indices) (v : x ∈ p.patch j)
    (B : ℝ) (a : 0 ≤ A) :
    B + A * price c R τ j ≤ p.allowance B A x := by
  let f := fun k ↦ price c R τ k * (A * (p.patch k).indicator (fun _ ↦ 1) x)
  have u (k) (_ : k ∈ p.cuts.indices) : 0 ≤ f k :=
    mul_nonneg (price_nonneg p.first.pos p.first.rate)
      (mul_nonneg a (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have e : f j = A*price c R τ j := by
    unfold f
    rw [indicator_of_mem v,mul_one,mul_comm]
  exact add_le_add_right (e.symm.trans_le (Finset.single_le_sum u m)) B

public theorem chart_of_allowance (u : Budget C) (l : limit C ≤ L)
    (e : 0 ≤ B) (a : 0 ≤ A) (g : Placement h c V r)
    (t : Slices h r (p.allowance B A)) :
    Distortion.Chart c V r (16*π*B + (A*(108*π)) * (512*(C+1048576))) :=
  t.chart g (p.allowance_integral _ u l e a)

end Run

public theorem allowances :
    ∃ τ C : ℝ, Available τ C ∧ ∀ c, InfiniteReturns c → ∀ L, limit C ≤ L →
    ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ R, 0 < R ∧ R ≤ δ ∧
    ∃ p : Run c R τ L, n ≤ p.i ∧ (∀ j ∈ p.cuts.indices, n ≤ j) ∧
    ∀ r B A : ℝ, 0 ≤ B → 0 ≤ A →
      Estimate r (p.allowance B A) (16*π*B + (A*(108*π)) * (512*(C+1048576))) := by
  obtain ⟨τ,C,t⟩ := available
  refine ⟨τ,C,t,fun c h L l δ d n ↦ ?_⟩
  obtain ⟨R,u,s,p,v,y,_⟩ := t.2.2 c h L l δ d n
  exact ⟨_,u,s,p,v,y,fun r _ _ e a ↦ p.allowance_integral r t.2.1 l e a⟩

end
end MandelbrotArea.Periods.Surgery
