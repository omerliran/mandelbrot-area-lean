module

public import MandelbrotArea.FoldVisits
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
A root whose whole fixed enlargement contains at most two to the number of encounters many roots.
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

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

@[expose] public def scale (K : ℝ) (m : ℕ) := (64*K)^(2^m : ℕ)

public lemma scale_large (s : 1 ≤ K) (m : ℕ) : 1 < scale K m :=
  one_lt_pow₀ (by linarith) (by positivity)

public lemma small (s : 1 ≤ K) (t : 0 < T) (d : i ≤ m)
    (v : ‖w‖^(2^i : ℕ) ≤ T/(scale K m*T)) : 64*K*‖w‖ ≤ 1 := by
  have p : 0 < 64*K := by linarith
  have x := pow_le_pow_right₀ (by linarith : 1 ≤ 64*K)
    (pow_le_pow_right₀ (show 1 ≤ (2:ℕ) by decide) d)
  rw [mul_comm (scale K m),← div_div,div_self t.ne',le_div_iff₀'
    (one_pos.trans (scale_large s m))] at v
  by_contra! r
  have u := one_lt_pow₀ r (show (2:ℕ)^i ≠ 0 by positivity)
  rw [mul_pow] at u
  exact u.not_ge ((mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ ‖w‖^(2^i : ℕ))).trans v)

namespace Chart
variable (h : Chart c c n R i g)
include h

public lemma interior (s : 1 ≤ K) (l : w ∈ disk) (b : 64*K*‖w‖ ≤ 1)
    (v : dist z c ≤ K*dist (g w) c) : z ∈ g '' disk := by
  have a := Univalent.growth h.ana h.inj (mem_ball_zero_iff.mp l)
  rw [h.base,← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos
    (sub_pos.mpr (mem_ball_zero_iff.mp l)))] at a
  have b' : ‖w‖ ≤ 1/64 := by
    linarith only [b,mul_le_mul_of_nonneg_right s (norm_nonneg w)]
  have p : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr (h.inj.deriv_ne_zero isOpen_ball
    Charts.center_mem (h.ana _ Charts.center_mem))
  have f : dist (g w) c ≤ 2*‖deriv g 0‖*‖w‖ := by
    have y : 1/2 ≤ (1-‖w‖)^2 := by nlinarith only [b',sq_nonneg ‖w‖]
    linarith only [a,mul_le_mul_of_nonneg_left y (dist_nonneg (x:=g w) (y:=c))]
  apply koebe_quarter h.ana h.inj
  rw [mem_ball,h.base]
  linarith only [p,v,mul_le_mul_of_nonneg_left b p.le,
    mul_le_mul_of_nonneg_left f (zero_le_one.trans s)]

end Chart

public theorem cluster (s : 1 ≤ K) (u : 0 < ‖critical n c‖)
    (v : Sparse c n (scale K m*‖critical n c‖) m) :
    ∃ y, (quad c)^[n] y = 0 ∧ ∃ I : Finset ℂ, I.card ≤ 2^m ∧ ∀ z,
      (quad c)^[n] z = 0 → dist z c ≤ K*dist y c → z ∈ I := by
  have x := lt_mul_of_one_lt_left u (scale_large s m)
  conv_lhs at x => rw [critical_eq]
  obtain ⟨J,d,g,h⟩ := chart x
  have l := v J d
  obtain ⟨w,p,e,b⟩ := h.nearby
  rw [← critical_eq] at b
  obtain ⟨I,a,f⟩ := h.roots
  have k := (Finset.card_image_le (f:=g) (s:=I)).trans
    (a.trans (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) l))
  refine ⟨_,e,I.image g,k,?_⟩
  intro z m t
  obtain ⟨q,y,rfl⟩ := h.interior s p (small s u l b) t
  exact Finset.mem_image.mpr ⟨q,f _ y m,rfl⟩

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
