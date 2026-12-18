module

public import MandelbrotArea.CarvedLift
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
# A large critical derivative places the mark near the rim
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

@[expose] public def weight (g : ℂ → ℂ) (v : ℂ) (R τ : ℝ) :=
  τ*R^2*(1-‖v‖)/(32 * ‖deriv g v‖)

public structure Payment (c : ℂ) (R τ : ℝ) (i : ℕ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  chart : ∃ f, Chart c R i f g
  mark : Univalent.Mark g c v (τ*R^2)
  far : τ*R^2 ≤ 2*dist (g 0) c
  big : 160*(1-‖v‖)*‖deriv g v‖ ≤ τ*R^2

namespace Payment
variable (paid : Payment c R τ i g v)
include paid

public lemma nonneg : 0 ≤ weight g v R τ :=
  div_nonneg (mul_nonneg paid.mark.pos.le (sub_nonneg.mpr paid.mark.lt.le)) (by positivity)

public lemma gross :
    ∃ t : ℝ, 1 ≤ t ∧ 40 ≤ ‖Univalent.turn g c v (τ*R^2) (Univalent.clock t)‖ ∧
      2 * weight g v R τ * t^2 ≤ ‖Univalent.turn g c v (τ*R^2) (Univalent.clock t)‖ := by
  apply paid.mark.gross paid.big paid.nonneg
  have l := mem_ball_zero_iff.mpr paid.mark.lt
  have p := norm_pos_iff.mpr (paid.mark.sheet.inj.deriv_ne_zero isOpen_ball l (paid.mark.sheet.ana _ l))
  unfold weight
  field_simp
  exact le_rfl

end Payment

public lemma Chart.pay (h : Chart c R i f g) (p : 0 < R) (q : 0 < τ)
    (m : v ∈ disk) (e : g v = c) (t : ‖z‖ ≤ 1/64) (r : τ*R^2 ≤ dist (g z) c)
    (a : 1048576 ≤ τ*R*‖dyn c i‖) :
    1/2 ≤ ‖v‖ ∧ Payment c R τ i g v := by
  have v₀ := mem_ball_zero_iff.mp m
  have u := slope_bound h.target h.bound v₀
  have s := h.critical_slope m e
  have d : 0 < ‖dyn c i‖ := pos_of_mul_pos_right (by linarith : 0 < τ*R*‖dyn c i‖)
    (by positivity)
  have j : 160*(1-‖v‖)*‖deriv g v‖ ≤ τ*R^2 := by
    rw [← s] at u
    apply le_of_mul_le_mul_right _ d
    linarith only [u,mul_le_mul_of_nonneg_right a p.le,p]
  have l : 1/2 ≤ ‖v‖ := by
    by_contra! w
    have b := one_loss h.source.ana h.source.inj t m
    rw [e] at b
    have y : (1/2)*dist (g z) c ≤ 3*‖deriv g v‖ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg) b
    have x : (1/2)*‖deriv g v‖ ≤ (1-‖v‖)*‖deriv g v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith only [r,j,y,x,show 0 < τ*R^2 by positivity]
  have b : c ∉ g '' ball 0 (1/2) := by
    rintro ⟨x,d,w⟩
    have eq := h.source.inj (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) d) m (w.trans e.symm)
    exact l.not_gt (eq ▸ mem_ball_zero_iff.mp d)
  exact ⟨l,⟨f,h⟩,⟨h.source,by positivity,norm_pos_iff.mp (by linarith),v₀,e⟩,
    by linarith [outside_half h.source.ana h.source.inj b t,
      dist_triangle (g z) (g 0) c,dist_nonneg (x:=g 0) (y:=c)],j⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
