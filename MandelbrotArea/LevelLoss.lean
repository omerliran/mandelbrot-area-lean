module

public import MandelbrotArea.FirstLarge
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A finite loss estimate at every renormalization level

Start from any connected set containing zero that maps into itself
under the return. Its image under the first iterate is a wide pullback.
The earlier split stops at the first wide pullback through c.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ}

variable {F : ℕ → ℝ}

@[expose] public def trackBack (c : ℂ) (n : ℕ) (i : ℕ) : ℂ := critical (n-i) c

public theorem First.cross (h : First c R τ n S) (l : τ ≤ 1/8) :
    ∃ r, Trail c R τ (trackBack c n) (n+1) r ∧ r < 64*R := by
  have b : Backward c (trackBack c n) n := by
    intro i p
    rw [trackBack,trackBack,critical_eq,critical_eq,show n-i=n-(i+1)+1 by omega,
      iterate_succ_apply']
  exact across h.pos h.rate l h.wide.1 h.wide.2.2.1 b
    (by simpa [trackBack,critical_eq] using h.wide.2.1) h.fails

public theorem wide_turn (d : IsPreconnected K) (e : (0:ℂ) ∈ K)
    (b : MapsTo ((quad c)^[n+1]) K K) (p : 0 < R)
    (u : ∀ z ∈ K, ‖z‖ ≤ R) (v : ∃ x ∈ K, R ≤ ‖x‖) :
    Wide c (2*R) (1/8) n (quad c '' K) := by
  obtain ⟨x,f,g⟩ := v
  refine ⟨d.image _ (show Continuous (quad c) from (entire c 1).continuous).continuousOn,
    ⟨0,e,by simp [quad]⟩,?_,_,mem_image_of_mem _ f,?_⟩
  · rintro _ ⟨z,w,rfl⟩
    exact mem_ball_zero_iff.mpr ((u _ (b w)).trans_lt (by linarith))
  rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  nlinarith [pow_le_pow_left₀ p.le g 2]

public theorem level_loss (h : InfiniteReturns c) (t : Level c (n+1) U V) :
    ∃ R, 0 < R ∧ IsGreatest (norm '' filled ((quad c)^[n+1]) U) R ∧
      ∃ i ≤ n, ‖critical i c‖ < 2*R ∧
        ∃ r, Trail c (2*R) (1/8) (trackBack c i) (i+1) r ∧ r < 64*(2*R) := by
  obtain ⟨x,g,a⟩ := t.restriction.compact.exists_isMaxOn ⟨0,t.critical⟩
    continuous_norm.continuousOn
  have b : critical n c ∈ filled ((quad c)^[n+1]) U := by
    rw [← zero_start]
    exact Level.advance t.critical
  have p := lt_of_lt_of_le (norm_pos_iff.mpr (h.no_center n)) (a b)
  have w := wide_turn t.connected.2 t.critical (n:=n) (c:=c) Level.advance p
    (fun _ m ↦ a m) ⟨x,g,le_rfl⟩
  obtain ⟨i,l,S,d⟩ := first_of_wide (by positivity) (by norm_num) w
  refine ⟨_,p,⟨⟨_,g,rfl⟩,?_⟩,_,l,d.visits,d.cross le_rfl⟩
  rintro _ ⟨z,m,rfl⟩
  exact a m

public theorem arbitrarily_small :
    ∃ τ : ℝ, 0 < τ ∧ ∀ c, InfiniteReturns c → ∀ δ : ℝ, 0 < δ →
      ∃ R, 0 < R ∧ R ≤ δ ∧ ∃ n, ‖critical n c‖ < R ∧
        ∃ r, Trail c R τ (trackBack c n) (n+1) r ∧ r < 64*R := by
  obtain ⟨τ,p,q,t⟩ := first_large
  refine ⟨τ,p,fun c a δ u ↦ ?_⟩
  obtain ⟨R,v,b,n,S,h⟩ := t c a δ u
  exact ⟨_,v,b,n,h.visits,h.cross q⟩

end
end MandelbrotArea.Periods.Renorm.Contraction
