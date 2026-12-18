module

public import MandelbrotArea.SurgeryFootprint
public import MandelbrotArea.SurgeryComposition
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
# An unconditional integrable distortion allowance in dynamical coordinates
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

@[expose] public def active (j : ℕ) := {x : ℂ | x ∈ ball (0:ℂ) 4 ∧ p.here j x}

public lemma active_open (j : ℕ) : IsOpen (p.active j) := by
  have f := ((p.orbit_analytic j).continuousOn.isOpen_inter_preimage isOpen_ball
    (isOpen_ball (x:=c) (ε:=8*(p.cuts.data j).phase)))
  have e : AnalyticOnNhd ℂ (fun x ↦ p.target (x/4)) (ball 0 4) :=
    fun _ m ↦ (p.visit.chart.target.ana _ (normalized m)).comp (f:=fun x : ℂ ↦ x/4)
      analyticAt_id.div_const
  have g := e.continuousOn.isOpen_inter_preimage isOpen_ball
    (isOpen_ball (x:=critical j c) (ε:=8*(p.cuts.data j).image))
  have q := f.union g
  rw [← inter_union_distrib_left] at q
  exact q

public lemma active_finite (j : ℕ) : volume (p.active j) ≠ ∞ :=
  measure_ne_top_of_subset (show p.active j ⊆ ball (0:ℂ) 4 from fun _ m ↦ m.1)
    measure_ball_lt_top.ne

/-- Compute the entire allowance from the one orbit, independently of any
candidate parameter map. A point pays for all the encounters it meets. -/
@[expose] public def profile (B A : ℝ) :=
  p.cuts.charge c R τ B (fun j z ↦ A * (p.active j).indicator (fun _ ↦ 1) z)

public lemma active_estimate (r : ℝ) (t : j ∈ p.cuts.indices) (a : 0 ≤ A) :
    Estimate r (fun z ↦ A * (p.active j).indicator (fun _ ↦ 1) z)
      ((A*(576*π))*(p.cuts.data j).margin^2) := by
  rw [mul_assoc A]
  exact (Estimate.patch r (p.active_open _).measurableSet (p.active_finite j)
    (p.area t)).mul a

/-- Uniform in depth, scale, angular positions and number of cuts. -/
public theorem integrate (r : ℝ) (u : Budget C) (e : 0 ≤ B) (a : 0 ≤ A) :
    Estimate r (p.profile B A)
      (16*π*B + (A*(576*π)) * (512*(C+1048576))) :=
  p.history.integrate p.first.pos p.first.rate u e (by positivity)
    (fun _ m ↦ p.active_estimate r m a)

public lemma floor (x : ℂ) (B : ℝ) (a : 0 ≤ A) : B ≤ p.profile B A x := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (price_nonneg p.first.pos p.first.rate)
    (mul_nonneg a (indicator_nonneg (fun _ _ ↦ zero_le_one) _))

public lemma headroom (m : j ∈ p.cuts.indices) (v : x ∈ p.active j) (B : ℝ) (a : 0 ≤ A) :
    B + A * price c R τ j ≤ p.profile B A x := by
  let f := fun k ↦ price c R τ k * (A * (p.active k).indicator (fun _ ↦ 1) x)
  have u (k) (_ : k ∈ p.cuts.indices) : 0 ≤ f k :=
    mul_nonneg (price_nonneg p.first.pos p.first.rate)
      (mul_nonneg a (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have e : f j = A*price c R τ j := by
    unfold f
    rw [indicator_of_mem v,mul_one,mul_comm]
  exact add_le_add_right (e.symm.trans_le (Finset.single_le_sum u m)) B

end Run

/-- Every infinitely renormalizable parameter has these profiles with all
times arbitrarily late and with the same integral bound. -/
public theorem profiles :
    ∃ τ C : ℝ, Available τ C ∧ ∀ c, InfiniteReturns c → ∀ L, limit C ≤ L →
    ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∃ R, 0 < R ∧ R ≤ δ ∧
    ∃ p : Run c R τ L, n ≤ p.i ∧ (∀ j ∈ p.cuts.indices, n ≤ j) ∧
    ∀ r B A : ℝ, 0 ≤ B → 0 ≤ A →
      Estimate r (p.profile B A) (16*π*B + (A*(576*π)) * (512*(C+1048576))) := by
  obtain ⟨τ,C,t⟩ := available
  refine ⟨τ,C,t,fun c h L l δ d n ↦ ?_⟩
  obtain ⟨R,u,s,p,v,y,_⟩ := t.2.2 c h L l δ d n
  exact ⟨_,u,s,p,v,y,fun r _ _ e a ↦ p.integrate r t.2.1 e a⟩

end
end MandelbrotArea.Periods.Surgery
