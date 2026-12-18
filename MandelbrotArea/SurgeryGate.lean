module

public import MandelbrotArea.SurgeryCrossing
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
# All intermediate phases stay away from zero near a fixed little filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tower

open Envelope

variable {q : ℕ} {W : Set ℂ}

public lemma intermediate (u : InfiniteReturns c) (a : Level c q U W)
    (p : 0 < i) (l : i < q) (k : y ∈ filled ((quad c)^[q]) U) :
    point c y i ≠ 0 := by
  intro h
  have z := a.common p l a.critical ⟨_,k,h⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  rw [zero_start] at z
  exact u.no_center _ z

@[expose] public def protectedAt (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) (i : ℕ) :=
  ∀ x ∈ ball c δ, ∀ y ∈ thickening δ (filled ((quad c)^[q]) U), δ ≤ ‖point x y i‖

public lemma protect_one (u : InfiniteReturns c) (a : Level c q U W)
    (p : 0 < i) (l : i < q) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, protectedAt c q U δ i := by
  let K := ({c} : Set ℂ) ×ˢ filled ((quad c)^[q]) U
  have k : IsCompact K := isCompact_singleton.prod a.restriction.compact
  let g := fun z : ℂ × ℂ ↦ ‖point z.1 z.2 i‖
  have v : Continuous g := (Expansion.point_continuous i).norm
  obtain ⟨r,b,h⟩ := k.exists_forall_le' v.continuousOn (a:=0) (by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x=c at hx
    subst x
    exact norm_pos_iff.mpr (intermediate u a p l hy))
  obtain ⟨η,m,t⟩ := k.exists_thickening_subset_open
    (isOpen_lt (continuous_const (y:=r/2)) v)
    (fun z d ↦ lt_of_lt_of_le (half_lt_self b) (h z d))
  filter_upwards [(show ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min η (r/2) from
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min m (half_pos b))))] with δ e x d y s
  obtain ⟨z,j,w⟩ := mem_thickening_iff.mp s
  have r₀ : (x,y) ∈ thickening η K :=
    mem_thickening_iff.mpr ⟨(c,z),⟨rfl,j⟩,by
      rw [Prod.dist_eq]; exact (max_lt (mem_ball.mp d) w).trans (lt_min_iff.mp e).1⟩
  exact ((lt_min_iff.mp e).2.trans (show r/2 < g (x,y) from t r₀)).le

public structure Gate (c : ℂ) (q : ℕ) (U : Set ℂ) (δ : ℝ) : Prop extends Buffer c q U δ where
  avoid : ∀ i, 0 < i → i < q → protectedAt c q U δ i

public theorem gate (u : InfiniteReturns c) (a : Level c q U W) :
    ∃ δ, Gate c q U δ := by
  obtain ⟨ε,e⟩ := buffer u a
  have k : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ Ioo 0 q, protectedAt c q U δ i :=
    (eventually_all_finite (finite_Ioo 0 q)).mpr fun _ h ↦ protect_one u a h.1 h.2
  have p : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have t : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds e.pos)
  obtain ⟨δ,h,v,l⟩ := (k.and (p.and t)).exists
  refine ⟨δ,⟨v,l.le.trans e.small,a.pos,fun i j m ↦ e.gap i j (by linarith),?_⟩,
    fun i p d ↦ h _ ⟨p,d⟩⟩
  intro x y
  obtain ⟨z,m,f⟩ := mem_thickening_iff.mp y
  exact e.stays (mem_thickening_iff.mpr ⟨z,m,f.trans l⟩)

end Tower

end
end MandelbrotArea.Periods.Surgery
