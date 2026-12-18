module

public import MandelbrotArea.CarvedDescent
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
# Uniformly bounded derivatives at arbitrarily deep critical visits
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

public lemma limit_pos (d : Budget C) : 0 < limit C := by
  have := d.1
  unfold limit
  positivity

public lemma Visit.near (h : Visit c R τ i f g v) : ‖critical i c‖ < 1024*R := by
  rw [h.chart.critical_value h.inside h.here]
  exact mem_ball_zero_iff.mp (h.chart.bound h.inside)

public lemma Visit.after (h : Visit c R τ i f g v) (q : 0 < τ)
    (b : τ*R*‖dyn c i‖ < limit C) : ‖dyn c (i+1)‖ < 2048 * limit C / τ := by
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,lt_div_iff₀ q]
  linarith only [b,mul_le_mul_of_nonneg_right h.near.le
    (mul_nonneg (norm_nonneg (dyn c i)) q.le)]

public theorem deep_visits :
    ∃ τ C : ℝ, 0 < τ ∧ Budget C ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ i f g v, Visit c R τ i f g v ∧
        τ*R*‖dyn c i‖ < limit C := by
  obtain ⟨C,d⟩ := budget
  obtain ⟨τ,p,l,t⟩ := first_large
  refine ⟨τ,C,p,d,fun c s δ a ↦ ?_⟩
  obtain ⟨R,r,k,_,_,h⟩ := t c s δ a
  obtain ⟨i,_,b⟩ := must_visit d h l
  exact ⟨_,r,k,i,b⟩

/-- A single absolute bound works at every infinitely renormalizable quadratic parameter,
    both for primitive and for satellite restrictions. -/
public theorem uniform_return :
    ∃ K : ℝ, 0 < K ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ᶠ i : ℕ in atTop, ‖critical i c‖ < δ ∧ ‖dyn c (i+1)‖ < K := by
  obtain ⟨τ,C,p,d,t⟩ := deep_visits
  have := limit_pos d
  refine ⟨2048 * limit C / τ,by positivity,fun c s δ a ↦ frequently_atTop.mpr ?_⟩
  intro n
  obtain ⟨ε,u,b,r⟩ := avoid_finite s a (Finset.range n)
  obtain ⟨R,_,l,i,_,_,_,h,w⟩ := t c s (ε/1024) (by positivity)
  have f : ‖critical i c‖ < ε := by linarith [h.near]
  exact ⟨i,le_of_not_gt (fun k ↦ f.asymm (r _ (Finset.mem_range.mpr k))),
    f.trans_le b,h.after p w⟩

public theorem level_return :
    ∃ K : ℝ, 0 < K ∧ ∀ {c n U V}, InfiniteReturns c → Level c (n+1) U V →
      ∃ R, 0 < R ∧ IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧
        ∃ i ≤ n, ‖critical i c‖ < 2048*R ∧ R*‖dyn c i‖ < K ∧ ‖dyn c (i+1)‖ < K := by
  obtain ⟨C,d⟩ := budget
  have y := limit_pos d
  refine ⟨16384*limit C,by positivity,?_⟩
  intro c n U V s v
  obtain ⟨x,g,a⟩ := v.restriction.compact.exists_isMaxOn ⟨0,v.critical⟩
    continuous_norm.continuousOn
  have b : critical n c ∈ filled ((quad c)^[n+1]) U := by
    rw [← zero_start]
    exact Level.advance v.critical
  have p := lt_of_lt_of_le (norm_pos_iff.mpr (s.no_center n)) (a b)
  have w := wide_turn v.connected.2 v.critical (n:=n) (c:=c) Level.advance p
    (fun _ m ↦ a m) ⟨x,g,le_rfl⟩
  obtain ⟨j,l,_,h⟩ := first_of_wide (by positivity) (by norm_num) w
  obtain ⟨i,k,_,_,_,t,u⟩ := must_visit d h le_rfl
  refine ⟨_,p,⟨⟨_,g,rfl⟩,?_⟩,i,k.trans l,by linarith [t.near],by linarith,
    by linarith [t.after (by norm_num) u]⟩
  rintro _ ⟨z,m,rfl⟩
  exact a m

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
