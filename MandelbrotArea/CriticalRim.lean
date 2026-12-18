module

public import MandelbrotArea.UniformReturn
public import MandelbrotArea.MarkSlope
public import MandelbrotArea.TransportEstimate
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
# The critical value cannot lie in an overly large inverse disk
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

/-- An upper bound for the inverse conformal radius follows
    by excluding a forward-invariant disk at the critical value. -/
public lemma Chart.no_sink (h : Chart c R i f g) (s : InfiniteReturns c)
    (p : 0 < R) (e : g v = c) :
    (1-‖v‖)*‖deriv g v‖ ≤ 4194304*R^2 := by
  by_contra! w
  have b : ball v (1-‖v‖) ⊆ disk := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have y := koebe_quarter' (h.source.ana.mono b) (h.source.inj.mono b)
  rw [e] at y
  apply Visits.no_trap s.exceptional_mem.1 (value_boundary s)
    (by positivity : 0 < (1024*R)^2) (Nat.succ_pos i)
  intro z t
  obtain ⟨u,d,rfl⟩ := y (closedBall_subset_ball (by linarith) t)
  rw [mem_closedBall,dist_eq_norm,iterate_succ_apply',h.solves _ (b d),quad,
    add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (h.bound (b d))).le _

@[expose] public def Short (σ τ : ℝ) :=
  0 < σ ∧ σ ≤ 1/2 ∧ 1342177280*σ ≤ τ

public lemma short_exists (p : 0 < τ) : ∃ σ, Short σ τ :=
  ⟨min (1/2) (τ/1342177280),by positivity,min_le_left _ _,by
    linarith [min_le_right ((1:ℝ)/2) (τ/1342177280)]⟩

namespace Visit
variable (h : Visit c R τ i f g v)
include h

public lemma rim : ‖v‖ < 1 := mem_ball_zero_iff.mp h.inside

public lemma source_pos : 0 < ‖deriv g v‖ :=
  norm_pos_iff.mpr (h.chart.source.inj.deriv_ne_zero isOpen_ball
    h.inside (h.chart.source.ana _ h.inside))

public lemma origin_pos : 0 < ‖deriv g 0‖ :=
  norm_pos_iff.mpr (h.chart.source.inj.deriv_ne_zero isOpen_ball
    Charts.center_mem (h.chart.source.ana _ Charts.center_mem))

public lemma wt (p : 0 < R) (q : 0 < τ) : 0 < weight g v R τ := by
  have := h.source_pos
  have := sub_pos.mpr h.rim
  unfold weight
  positivity

public lemma far (l : 1/2 ≤ ‖v‖) : τ*R^2 ≤ 2*dist (g 0) c := by
  obtain ⟨z,t,r⟩ := h.wide
  have b : c ∉ g '' ball 0 (1/2) := by
    rintro ⟨x,d,w⟩
    have eq := h.chart.source.inj (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) d)
      h.inside (w.trans h.here.symm)
    exact l.not_gt (eq ▸ mem_ball_zero_iff.mp d)
  linarith [outside_half h.chart.source.ana h.chart.source.inj b t,
    dist_triangle (g z) (g 0) c,dist_nonneg (x:=g 0) (y:=c)]

public lemma mark (p : 0 < R) (q : 0 < τ) (l : 1/2 ≤ ‖v‖) :
    Univalent.Mark g c v (τ*R^2) :=
  ⟨h.chart.source,by positivity,norm_pos_iff.mp (by linarith),h.rim,h.here⟩

public lemma loads (s : InfiniteReturns c) (p : 0 < R) (q : 0 < τ) (l : 1/2 ≤ ‖v‖)
    (a : Short σ τ) :
    Univalent.Paid (Univalent.turn g c v (τ*R^2)) ((σ/2) * weight g v R τ) := by
  have u := a.1
  have b := h.source_pos
  refine (h.mark p q l).paid u a.2.1 ?_
    (mul_nonneg (by positivity) (h.wt p q).le) ?_
  · linarith only [mul_le_mul_of_nonneg_left (h.chart.no_sink s p h.here) u.le,
      mul_le_mul_of_nonneg_right a.2.2 (sq_nonneg R)]
  unfold weight
  apply le_of_eq
  field_simp
  ring

end Visit

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
