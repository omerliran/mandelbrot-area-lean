module

public import MandelbrotArea.CubicCenter
public import MandelbrotArea.CircuitPole
public import MandelbrotArea.AnalyticCollar
public import MandelbrotArea.NeutralBoundary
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Zeros of the dynamical derivative on a full multiplier chart

On the closed parameter disk the only possible zero is at the origin.
Its exact multiplicity counts complete circuits.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {p q' j' k' N M₀ : ℕ} {L C A : ℝ}
open Recurrence

open Susceptibility
variable {H : ↑components}

public lemma dyn_analytic (c : ℂ) (i : ℕ) :
    AnalyticAt ℂ (fun z ↦ dyn z i) c := by
  induction i with
  | zero => simpa only [dyn,orbit] using
      (analyticAt_const (𝕜:=ℂ) (x:=c) (v:=(1:ℂ)))
  | succ i h =>
    simp only [dyn_succ]
    exact (analyticAt_const.mul ((critical_entire i).analyticAt c)).mul h

public lemma on_chart (h : z ∈ closedBall (0:ℂ) 1) :
    AnalyticAt ℂ (Arc.extended H) z :=
  (Collar.spec H).analytic z (closedBall_subset_closedBall
    (le_add_of_nonneg_right (Collar.spec H).pos.le) h)

public lemma rim_mem (H : ↑components) (d : ‖z‖ = 1) : Arc.extended H z ∈ frontier M := by
  have t := Collar.spec H
  obtain ⟨y,e⟩ := t.equation z (mem_closedBall_zero_iff.mpr
    (d.le.trans (le_add_of_nonneg_right t.pos.le)))
  rw [cycleSystem,Prod.mk.injEq,sub_eq_zero] at e
  dsimp only at e
  exact NeutralCycle.boundary (mem_iUnion.mpr ⟨period H-1,y,e.1,by rw [e.2,d]⟩)

public lemma rim_noShort (H : ↑components) (d : ‖z‖ = 1) (n : ℕ) :
    NoShort (Arc.extended H z) n := fun _ _ w ↦
  (frontier_subset (rim_mem H d)).2 (mem_iUnion.mpr ⟨_,w⟩)

public lemma center_identity (d : c ∈ H.val) (f : c ∈ centers) : c = (central H).val := by
  let a : ↑centers := ⟨c,f⟩
  have v : componentOf a = H := by
    by_contra l
    exact disjoint_left.mp (components_disjoint (componentOf a).property H.property
      (fun k ↦ l (Subtype.ext k))) (center_mem a) d
  exact congrArg Subtype.val (center_bijection.1 (v.trans (central_spec H).symm))

public lemma chart_ne (H : ↑components) (h : z ∈ closedBall (0:ℂ) 1) (u : z ≠ 0) (n : ℕ) :
    dyn (Arc.extended H z) n ≠ 0 := by
  rcases (mem_closedBall_zero_iff.mp h).eq_or_lt with d|d
  · exact (rim_noShort H d n).nonzero
  have c := mem_ball_zero_iff.mpr d
  rw [Arc.restrict H c]
  apply dyn_before_return
  intro i _ l
  have v : Dirichlet.g H z ∈ H.val := by
    rw [← Dirichlet.image H]
    exact ⟨z,c,rfl⟩
  exact u ((inverseBranch (central H)).injective c (mem_ball_self one_pos)
    ((center_identity v ⟨i,l⟩).trans (inverseBranch (central H)).center.symm))

public lemma chart_order (H : ↑components) (n : ℕ) :
    HasOrder (n/period H) (fun z ↦ dyn (Arc.extended H z) n) := by
  have e : index (central H) + 1 = period H := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos H)]
  have r : n % period H ≤ index (central H) := by
    have := Nat.mod_lt n (period_pos H)
    omega
  have o := Susceptibility.order (inverseBranch (central H))
    (index_spec (central H)).2 (n/period H) r
  rw [e,Nat.div_add_mod] at o
  apply o.of_eventuallyEq
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w h
  simp only [Arc.restrict H h,Dirichlet.g]

end
end MandelbrotArea.Periods.Renorm.Visits
