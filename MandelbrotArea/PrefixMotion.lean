module

public import MandelbrotArea.MarkedPrefix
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
# Two-sided displacement and avoidance throughout the orbit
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

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

namespace Prefix
variable (h : Prefix c x j r)
include h

public lemma distortion (l : i ≤ j) (b : dist y x * ‖mulAt c x j‖ ≤ 10^8*r) :
    dist ((quad c)^[i] y) ((quad c)^[i] x) ≤ 2*dist y x * ‖mulAt c x i‖ ∧
      ‖mulAt c y i‖ ≤ 2 * ‖mulAt c x i‖ := by
  have w : 8*dist y x < 10^11*r / ‖mulAt c x j‖ :=
    (lt_div_iff₀ h.regular).mpr (by linarith only [b,h.pos])
  have q := physical_growth ((iterate_entire _ _).mono (subset_univ _))
    (h.injective l (div_mul_cancel₀ _ h.regular.ne').le) w
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at q
  exact q

public lemma lower (b : dist y x * ‖mulAt c x j‖ ≤ 10^8*r) :
    dist y x * ‖mulAt c x j‖ ≤ 4*dist ((quad c)^[j] y) ((quad c)^[j] x) := by
  have t := h.injective le_rfl (R:=10^11*r/‖mulAt c x j‖) (div_mul_cancel₀ _ h.regular.ne').le
  have w : dist y x < 10^11*r/‖mulAt c x j‖ :=
    (lt_div_iff₀ h.regular).mpr (by linarith only [b,h.pos])
  have a := ball_subset_ball (x:=x) w.le
  by_contra! e
  have d : (quad c)^[j] y ∈ ball ((quad c)^[j] x) (dist y x * ‖deriv ((quad c)^[j]) x‖/4) := by
    rw [mem_ball,(state _ _ _).2.deriv]
    exact lt_div_iff₀' (by norm_num : (0:ℝ)<4) |>.mpr e
  obtain ⟨z,m,u⟩ := koebe_quarter' ((iterate_entire c j).mono (subset_univ _)) (t.mono a) d
  exact (mem_ball.mp m).ne (by rw [t (a m) (mem_ball.mpr w) u])

public lemma prior (l : i < j) (b : dist y x * ‖mulAt c x j‖ ≤ 10^8*r) :
    10^74*r ≤ ‖(quad c)^[i] y‖ := by
  let R := 10^11*r/‖mulAt c x j‖
  have q : R * ‖mulAt c x j‖ ≤ 10^11*r := (div_mul_cancel₀ _ h.regular.ne').le
  have k : R*‖deriv ((quad c)^[i]) x‖/4 ≤ ‖(quad c)^[i] x‖ := by
    by_contra! e
    rw [← dist_zero_left] at e
    obtain ⟨z,u,d⟩ := koebe_quarter' ((iterate_entire c i).mono (subset_univ _))
      (h.injective l.le q) (mem_ball.mpr e)
    have t := (h.injective le_rfl q).deriv_ne_zero isOpen_ball u (iterate_entire c j _ (mem_univ _))
    rw [(state _ _ _).2.deriv,Rigidity.precritical_zero l d] at t
    exact t rfl
  have d : 16*dist y x ≤ R := (le_div_iff₀ h.regular).mpr (by linarith only [b,h.pos])
  rw [(state _ _ _).2.deriv] at k
  change R * ‖mulAt c x i‖/4 ≤ _ at k
  have u := (h.distortion l.le b).1
  rw [dist_comm,dist_eq_norm] at u
  linarith only [k,u,mul_le_mul_of_nonneg_right d (norm_nonneg (mulAt c x i)),h.far _ l,h.pos,
    norm_sub_norm_le ((quad c)^[i] x) ((quad c)^[i] y)]

end Prefix

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
