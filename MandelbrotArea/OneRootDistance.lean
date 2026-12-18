module

public import MandelbrotArea.OneRootInjective
public import MandelbrotArea.SourceSymmetry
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
A diameter estimate for the inner part of a one-root sublevel component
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

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

namespace Sublevel
variable {U V : Set ℂ} {a b u : ℂ} {D K ε η : ℝ} {F G : ℂ → ℂ}

namespace OneRoot
variable (s : OneRoot U F L a)
include s

public lemma inverse :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 (L/2)) ∧ InjOn g (ball 0 (L/2)) ∧
      g 0 = a ∧ ‖deriv g 0‖*‖deriv F a‖ = 1 ∧
      ∀ x ∈ U, ‖F x‖ < L/2 → g (F x) = x := by
  let V := U ∩ F ⁻¹' ball 0 (L/2)
  have b : a ∈ V := ⟨s.mem,mem_ball_zero_iff.mpr (by rw [s.root,norm_zero]; exact half_pos s.positive)⟩
  have o : IsOpen V := isOpen_iff_mem_nhds.mpr fun z u ↦
    inter_mem (s.op.mem_nhds u.1) ((s.ana z (subset_closure u.1)).continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds u.2))
  let g := invFunOn F V
  have e (z) (v : z ∈ ball (0:ℂ) (L/2)) : z ∈ F '' V := by
    obtain ⟨x,p,rfl⟩ := s.exists_preimage v
    exact ⟨x,⟨p,v⟩,rfl⟩
  have h : AnalyticOnNhd ℂ g (ball 0 (L/2)) := by
    intro z v
    obtain ⟨x,w,rfl⟩ := e z v
    exact inverse_analytic o s.injective w (s.ana _ (subset_closure w.1))
  have j : g ∘ F =ᶠ[𝓝 a] id := (o.eventually_mem b).mono fun _ t ↦
    s.injective.leftInvOn_invFunOn t
  have t := j.deriv_eq
  rw [deriv_comp _ (h _ b.2).differentiableAt (s.ana _ (subset_closure s.mem)).differentiableAt,
    deriv_id',s.root] at t
  refine ⟨g,h,?_,by rw [← s.root]; exact j.self_of_nhds,by rw [← norm_mul,t,norm_one],
    fun _ u v ↦ s.injective.leftInvOn_invFunOn ⟨u,mem_ball_zero_iff.mpr v⟩⟩
  intro z p y q k
  exact (invFunOn_pos (e _ p)).2.symm.trans
    ((congrArg F k).trans (invFunOn_pos (e _ q)).2)

public theorem distance (t : x ∈ U) (u : 16*‖F x‖ < L) :
    dist x a * ‖deriv F a‖ ≤ 2*‖F x‖ := by
  obtain ⟨g,h,i,q,d,b⟩ := s.inverse
  have p := physical_growth (z:=F x) h i (by rw [dist_zero_right]; linarith only [u])
  rw [b x t (by linarith only [u,s.positive]),q,dist_zero_right] at p
  exact (mul_le_mul_of_nonneg_right p.1 (norm_nonneg _)).trans_eq (by rw [mul_assoc,d,mul_one])

end OneRoot

end Sublevel

end
end MandelbrotArea.Periods.Renorm.Visits
