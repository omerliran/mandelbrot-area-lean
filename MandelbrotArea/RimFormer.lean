module

public import MandelbrotArea.GuardedVisits
public import MandelbrotArea.PreimageDrop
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
# Earlier preimages from the two marked orbits in the same chart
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

open Visits.Punctures.Preimages

public lemma compare_omitted (h : AnalyticOnNhd ℂ f disk) (d : InjOn f disk)
    (b : 0 ∉ f '' disk) (m : ‖v‖ < 1) : (1-‖v‖)^2 * ‖f 0‖ ≤ 9 * ‖f v‖ := by
  have l : ball v (1-‖v‖) ⊆ disk :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have t : (1-‖v‖)*‖deriv f v‖/4 ≤ ‖f v‖ := by
    by_contra! k
    apply b
    apply image_mono l
    apply koebe_quarter' (h.mono l) (d.mono l)
    rwa [mem_ball,dist_zero_left]
  have a := mul_le_mul_of_nonneg_left (Univalent.reverse_growth h d m).1 (sub_pos.mpr m).le
  have w : (1-‖v‖)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith [norm_nonneg v])
  linarith only [a,t,mul_le_mul_of_nonneg_right w (norm_nonneg (f v)),
    mul_le_mul_of_nonneg_left (norm_sub_norm_le (f 0) (f v)) (sq_nonneg (1-‖v‖))]

public lemma Visit.former (h : Visit c R τ i f g v) (l : j < i) :
    ∃ y, Earlier c i y ∧ (1-‖v‖)^4 * dist y c ≤ 81 * ‖critical j c‖^2 := by
  have k := h.chart.string
  have e : (quad c)^[i] (g 0) = 0 := (h.chart.solves _ Charts.center_mem).trans h.chart.base
  refine ⟨images c g (j+1) 0,⟨i-(j+1),by omega,?_⟩,?_⟩
  · rw [images,comp_apply,← iterate_add_apply,Nat.sub_add_cancel l]
    exact e
  have t := compare_omitted (k.hol _ l.le) (k.inj _ l.le) (by
    rintro ⟨z,u,hz⟩
    exact h.chart.noncritical l ⟨z,u,rfl⟩ hz) h.rim
  rw [(h.marked_image j).1] at t
  rw [k.step j l _ Charts.center_mem,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  linarith only [pow_le_pow_left₀ (by positivity) t 2]

variable {w : ℝ}

@[expose] public def formerCost (C : ℝ) := 81 * (4*limit C)^2

public theorem Buffered.former (h : Buffered c i f g v R τ σ α C w)
    (ds : Saving α C) (l : j < i) :
    ∃ y, Earlier c i y ∧ w^4 * dist y c ≤ formerCost C * ‖critical j c‖^2 := by
  obtain ⟨y,t,k⟩ := h.toVisit.former l
  refine ⟨_,t,?_⟩
  have m := pow_le_pow_left₀ (sq_nonneg w) (h.margin ds) 2
  rw [formerCost]
  linarith only [mul_le_mul_of_nonneg_right m (dist_nonneg (x:=y) (y:=c)),
    mul_le_mul_of_nonneg_left k (sq_nonneg (4*limit C))]

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
