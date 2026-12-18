module

public import MandelbrotArea.JointBound
public import MandelbrotArea.CentralInverse
public import MandelbrotArea.TargetChart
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A round central inverse and a lower bound on the return scale
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

@[expose] public def branch (f g : ℂ → ℂ) := g ∘ invFunOn f disk

public lemma Chart.branch_apply (h : Chart c R i f g) (m : z ∈ disk) :
    branch f g (f z) = g z := congrArg g (h.target.inj.leftInvOn_invFunOn m)

public lemma Chart.branch_zero (h : Chart c R i f g) :
    branch f g 0 = g 0 := by simpa only [h.base] using h.branch_apply Charts.center_mem

public lemma Visit.round (h : Visit c R τ i f g v) (p : 0 < R) :
    CentralInverse c i (64*R) (branch f g) := by
  have j := DiskMap.of_bij h.chart.target.ana h.chart.target.inj.bijOn_image
  have b : ball 0 (64*R) ⊆ f '' disk := by
    have y := koebe_quarter h.chart.target.ana h.chart.target.inj
    rw [h.chart.base] at y
    exact (ball_subset_ball (by linarith [h.depth])).trans y
  refine ⟨by positivity,fun z m ↦ ?_,fun z m ↦ ?_⟩
  · exact (h.chart.source.ana _ (invFunOn_pos (b m)).1).comp (j.inverse z (b m))
  exact (h.chart.solves _ (invFunOn_pos (b m)).1).trans (invFunOn_pos (b m)).2

public lemma Visit.marked (h : Visit c R τ i f g v) :
    branch f g (critical i c) = c := by
  rw [h.chart.critical_value h.inside h.here,h.chart.branch_apply h.inside,h.here]

public lemma Visit.off (h : Visit c R τ i f g v) (s : InfiniteReturns c) : c ≠ g 0 := by
  intro e
  exact s.no_center i ((h.chart.critical_value Charts.center_mem e.symm).trans h.chart.base)

public lemma Visit.inside_loss (h : Visit c R τ i f g v) (s : InfiniteReturns c)
    (j : ‖critical i c‖ ≤ R) : 1 ≤ 16 * ‖critical i c‖ * ‖dyn c i‖ := by
  have p := norm_pos_iff.mpr (s.no_center i)
  have k := h.round (p.trans_le j)
  have b : ball (critical i c) ‖critical i c‖ ⊆ ball 0 (64*R) :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have e := congrArg norm (k.derivative (b (mem_ball_self p)))
  rw [h.marked,norm_mul,norm_one] at e
  change ‖dyn c i‖ * _ = 1 at e
  by_contra! t
  have m : (2*‖critical i c‖)^2 < ‖critical i c‖*‖deriv (branch f g) (critical i c)‖/4 := by
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (dyn c i))
    linarith only [mul_lt_mul_of_pos_left t p,congrArg (‖critical i c‖ * ·) e]
  have y := koebe_quarter' (k.ana.mono b) (k.inj.mono b)
  rw [h.marked] at y
  apply Visits.no_trap s.exceptional_mem.1 (value_boundary s)
    (by positivity : 0 < (2*‖critical i c‖)^2) (Nat.succ_pos i)
  intro z a
  obtain ⟨u,d,rfl⟩ := y (closedBall_subset_ball m a)
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',k.inv _ (b d),quad,
    add_sub_cancel_right,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have l := mem_ball.mp d
  rw [dist_eq_norm] at l
  linarith [norm_sub_norm_le u (critical i c)]

variable {w : ℝ}

public lemma Controlled.comparable (h : Controlled c i f g v R τ σ α C w)
    (s : InfiniteReturns c) (d : Saving α C) (p : 0 < R) (q : 0 < τ) (u : Short σ τ) :
    R ≤ (1 + 16 * jointBound α C τ σ) * ‖critical i c‖ := by
  have y := mul_nonneg (d.jointBound_pos q u).le (norm_nonneg (critical i c))
  rcases le_total ‖critical i c‖ R with l|l
  · linarith only [mul_le_mul_of_nonneg_left (h.toVisit.inside_loss s l) p.le,
      mul_le_mul_of_nonneg_right (h.before d p q u) (norm_nonneg (critical i c)),
      norm_nonneg (critical i c)]
  linarith

/-- The continuation records which sheet of the inverse is used even
    when the critical return lies outside its central round subdisk. -/
public structure Continues (c : ℂ) (i : ℕ) (r : ℝ) (ψ : ℂ → ℂ) : Prop where
  extendsTo : ∃ V, IsOpen V ∧ IsPreconnected V ∧ ball 0 r ⊆ V ∧ critical i c ∈ V ∧
    AnalyticOnNhd ℂ ψ V ∧ ∀ z ∈ V, (quad c)^[i] (ψ z) = z

public lemma Visit.continues (h : Visit c R τ i f g v) :
    Continues c i (64*R) (branch f g) := by
  have j := DiskMap.of_bij h.chart.target.ana h.chart.target.inj.bijOn_image
  refine ⟨f '' disk,j.openImage _ isOpen_ball Subset.rfl,
    (convex_ball (0:ℂ) 1).isPreconnected.image f h.chart.target.ana.continuousOn,
    ?_,?_,fun z m ↦ ?_,fun z m ↦ ?_⟩
  · have y := koebe_quarter h.chart.target.ana h.chart.target.inj
    rw [h.chart.base] at y
    exact (ball_subset_ball (by linarith [h.depth])).trans y
  · rw [h.chart.critical_value h.inside h.here]
    exact mem_image_of_mem _ h.inside
  · exact (h.chart.source.ana _ (invFunOn_pos m).1).comp (j.inverse z m)
  exact (h.chart.solves _ (invFunOn_pos m).1).trans (invFunOn_pos m).2

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
