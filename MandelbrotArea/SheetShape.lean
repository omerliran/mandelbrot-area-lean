module

public import MandelbrotArea.SheetExtension
public import MandelbrotArea.SheetCore
public import MandelbrotArea.SheetGrowth
public import MandelbrotArea.PerturbRadius
public import MandelbrotArea.KoebeGrowth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform component shape and proximity for weak cycles
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Sheets
noncomputable section

open NeutralCycle
variable {U : ↑components} {c a z t w v u : ℂ} {R S r d D ε δ : ℝ} {n p q m k j : ℕ}
  {V W : Set ℂ} {f g F G : ℂ → ℂ}

/-- The inverse image of the multiplier half-disk contains a definite
round disk even though the extension need not be injective. -/
public lemma inner_disk (U : ↑components) :
    ball (central U).val (1/(8*jac U)) ⊆ Dirichlet.g U '' ball (0:ℂ) (1/2) := by
  have sub : ball (0:ℂ) (1/2) ⊆ ball (0:ℂ) 1 := ball_subset_ball (by norm_num)
  have a : AnalyticOnNhd ℂ (Dirichlet.g U) (ball 0 1) := (inverseBranch (central U)).analytic
  have b : InjOn (Dirichlet.g U) (ball 0 1) := (inverseBranch (central U)).injective
  have k := koebe_quarter' (a.mono sub) (b.mono sub)
  have v : (1:ℝ)/(8*jac U) = 1/2*‖deriv (Dirichlet.g U) 0‖/4 := by
    have p := jac_pos U
    field_simp
    nlinarith only [Perturbation.Atlas.deriv_id U]
  rw [v]
  rw [show Dirichlet.g U 0 = (central U).val from (inverseBranch (central U)).center] at k
  exact k

/-- With a uniform reduction in radius, every sheet omits the inner
parameter disk on the outer multiplier annulus. -/
public theorem omission :
    ∃ L : ℝ, 1 < L ∧ ∀ {U : ↑components} {R : ℝ} {F : ℂ → ℂ}, R ≤ L → Sheet U R F →
      ∀ w ∈ ball (0:ℂ) R, 1 ≤ ‖w‖ → 1/(8*jac U) ≤ dist (F w) (central U).val := by
  obtain ⟨L,one,gap⟩ := core
  refine ⟨L,one,?_⟩
  intro U R F b h w m r
  by_contra! y
  obtain ⟨u,a,eq⟩ := inner_disk U (mem_ball.mpr y)
  have small := mem_ball_zero_iff.mp a
  obtain ⟨z,fix,mu,ex⟩ := h.fibers w m
  rcases r.eq_or_lt with e|l
  · have mem : F w ∈ U.val := by
      rw [← eq,← Dirichlet.image]
      exact mem_image_of_mem _ (mem_ball_zero_iff.mpr (by linarith : ‖u‖ < 1))
    have unit : ‖mulAt (F w) z (period U)‖ = 1 := by rw [mu]; exact e.symm
    have p : period U = period U - 1 + 1 := (Nat.sub_add_cancel (period_pos U)).symm
    rw [p] at fix unit
    have d := NeutralCycle.boundary (c := F w)
      (mem_iUnion.mpr ⟨_,z,(state _ _ _).1.trans fix,unit⟩)
    exact d.2 (interior_maximal (component_sub U) (component_open U.property) mem)
  · have mark := ex (fun e ↦ by rw [e,norm_one] at l; exact lt_irrefl _ l)
    rw [← eq] at mark mu
    have low := gap small.le mark (by rw [mu]; exact l)
    rw [mu] at low
    exact ((mem_ball_zero_iff.mp m).trans_le b).not_ge low

public lemma Regular.mono (h : Regular R) (s : S ≤ R) : Regular S :=
  fun ex l b ↦ h ex l (b.trans_le s)

/-- The same constant controls all component shapes and all nearby
strictly repelling cycles, including marks outside the connectedness locus. -/
public theorem control (h : Regular R) (one : 1 < R) :
    ∃ S D : ℝ, 1 < S ∧ 0 < D ∧
      (∀ (U : ↑components) (y : ℂ), y ∈ U.val →
        dist y (central U).val ≤ D * (1 / jac U)) ∧
      ∀ {c z : ℂ} {n : ℕ}, ExactMark c z (n+1) → 1 < ‖mulAt c z (n+1)‖ →
        ‖mulAt c z (n+1)‖ < S → ∃ U : ↑components, period U = n+1 ∧
          dist c (central U).val ≤ D * (1 / jac U) := by
  obtain ⟨L,p,om⟩ := omission
  let T := min (min R 2) L
  have x : 1 < T := lt_min (lt_min one (by norm_num)) p
  have b : T ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have t : T ≤ 2 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨D,d,g⟩ := growth x t
  have useSheet (U : ↑components) : ∃ F, Sheet U T F ∧
      ∀ w : ℂ, ‖w‖ ≤ (1+T)/2 → dist (F w) (central U).val ≤ D*(1/jac U) := by
    obtain ⟨F,k⟩ := extend (h.mono b) x t U
    exact ⟨F,k,g k (om (min_le_right _ _) k)⟩
  have s : 1 < (1+T)/2 := by linarith
  refine ⟨(1+T)/2,D,s,d,?_,?_⟩
  · intro U y m
    obtain ⟨F,k,u⟩ := useSheet U
    rw [← Dirichlet.image] at m
    obtain ⟨w,v,rfl⟩ := m
    rw [← k.agrees v]
    exact u w ((mem_ball_zero_iff.mp v).trans s).le
  · intro c z n mark l a
    have ne : mulAt c z (n+1) ≠ 1 := fun e ↦ l.ne (by rw [e,norm_one])
    obtain ⟨U,f,eq⟩ := represents (h.mono b) x t mark rfl ne (a.trans (by linarith))
    obtain ⟨F,k,u⟩ := useSheet U
    exact ⟨U,f,by rw [← eq F k]; exact u _ a.le⟩

end
end MandelbrotArea.Periods.Sheets
