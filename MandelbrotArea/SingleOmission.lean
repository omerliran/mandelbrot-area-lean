module

public import MandelbrotArea.ClosestBasis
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
Comparing the marked section with all the other moving roots

The section can meet only its own mark. Each other relative
difference misses zero and attains one just at the center.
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

public lemma Single.once (d : Single b a R n) (h : Basis b R n g Y) (e : g a = a)
    (u : Z ∈ marks b R n g Y) (v : Z ≠ 0) :
    Once (fun t ↦ (Z t-coord g Y id t)/Z t) b a R := by
  have z (t) (p : t ∈ ball b R) : Z t ≠ 0 := h.frame.distinct u h.zero v t p
  have o := h.frame.ana _ u
  refine ⟨fun t p ↦ ((o _ p).sub (h.chart analyticOnNhd_id _ p)).div (o _ p) (z _ p),
    fun _ p ↦ div_ne_zero (sub_ne_zero.mpr (d.other h e u v p).symm) (z _ p),?_,?_⟩
  · rw [coord,id_eq,e,sub_self,zero_div,sub_zero,div_self (z _ d.mem)]
  intro t p l
  have r := (div_eq_one_iff_eq (z _ p)).mp l
  have y : t - g t = 0 :=
    (div_eq_zero_iff.mp (sub_eq_self.mp r)).resolve_right (h.sub p)
  apply d.only _ p
  rw [critical_eq]
  exact (congrArg ((quad t)^[n]) (sub_eq_zero.mp y)).trans (h.origin.ends t p)

public lemma Frame.floor (h : Frame S b R) (d : Core b R r D L) (u : Z ∈ S)
    (v : Z ≠ 0) (p : c ∈ closedBall b r) (w : 1 ≤ ‖Z c‖) (q : x ∈ closedBall b r) :
    1 ≤ cost L 1 * ‖Z x‖ := by
  by_cases j : Z = 1
  · rw [j,Pi.one_apply,norm_one,mul_one]
    exact cost_one le_rfl _
  have r := h.omits u v j
  have y := d.apply p q r.inv le_rfl (by rw [norm_inv]; exact inv_le_one_of_one_le₀ w)
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (r.nz _ (d.inside q)))] at y
  exact y

@[expose] public def budget (L : ℝ) := 1+cost L 1 * toll L

public lemma budget_lb (L : ℝ) : 1+toll L ≤ budget L := by
  unfold budget
  nlinarith only [toll_one L,cost_one le_rfl L]

public lemma budget_one (L : ℝ) : 1 ≤ budget L := by
  linarith only [budget_lb L,toll_one L]

public lemma Single.upper (s : Single b a R n) (h : Basis b R n g Y) (e : g a = a)
    (d : Core b R r D L) (p : a ∈ closedBall b r) (q : x ∈ closedBall b r) :
    ‖coord g Y id x‖ ≤ budget L := by
  have t := ((s.once h e h.one one_ne_zero).bounds d p q).1
  rw [Pi.one_apply,div_one] at t
  have l := norm_sub_le (1:ℂ) (1-coord g Y id x)
  rw [sub_sub_cancel,norm_one] at l
  exact l.trans ((add_le_add le_rfl t).trans (budget_lb L))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
