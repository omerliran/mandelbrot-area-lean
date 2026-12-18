module

public import MandelbrotArea.QuietBasis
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
Motion relative to a mark avoiding the diagonal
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

@[expose] public def reserve (L : ℝ) (q : ℕ) := 1 + cost L 1 * ceiling L q

public lemma reserve_lb (L : ℝ) (q : ℕ) : 1+ceiling L q ≤ reserve L q := by
  unfold reserve
  nlinarith only [ceiling_one L q,cost_one le_rfl L]

public lemma reserve_one (L : ℝ) (q : ℕ) : 1 ≤ reserve L q := by
  linarith only [reserve_lb L q,ceiling_one L q]

public theorem Few.bounds (s : Few b R n q) (h : Basis b R n g Y) (e : g a = a)
    (d : Core b R r D L) (p : a ∈ closedBall b r) (w : x ∈ closedBall b r)
    (u : Z ∈ quiet b R n g Y) (j : Z ≠ 0) :
    ‖Z x-coord g Y id x‖ ≤ ceiling L q * ‖Z x‖ ∧
    ‖Z x‖ ≤ ceiling L q * ‖Z x-coord g Y id x‖ := by
  have o := s.limited h u j
  have z (t) (v : t ∈ closedBall b r) : Z t ≠ 0 := h.frame.distinct u.1 h.zero j _ (d.inside v)
  have y : (Z a-coord g Y id a)/Z a = 1 := by
    rw [coord,id_eq,e,sub_self,zero_div,sub_zero,div_self (z a p)]
  have t := o.bound d p y w
  have l := o.inv.bound d p (by rw [y,inv_one]) w
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (z x w))] at t
  have v := sub_ne_zero.mpr (u.2.resolve_left j x (d.inside w)).symm
  rw [inv_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr v)] at l
  exact ⟨t,l⟩

public theorem Few.upper (s : Few b R n q) (h : Basis b R n g Y) (e : g a = a)
    (f : Frame (quiet b R n g Y) b R) (d : Core b R r D L)
    (p : a ∈ closedBall b r) (w : x ∈ closedBall b r) :
    ‖coord g Y id x‖ ≤ reserve L q := by
  have t := (s.bounds h e d p w f.one one_ne_zero).1
  rw [Pi.one_apply,norm_one,mul_one] at t
  have l := norm_sub_le (1:ℂ) (1-coord g Y id x)
  rw [sub_sub_cancel,norm_one] at l
  exact l.trans ((add_le_add le_rfl t).trans (reserve_lb L q))

public lemma Few.guard (s : Few b R n q) (h : Basis b R n g Y) (e : g a = a)
    (d : Core b R r D L) (p : a ∈ closedBall b r) (w : x ∈ closedBall b r)
    (v : c ∈ closedBall b r) (u : Z ∈ quiet b R n g Y) (j : Z ≠ 0) (k : 1 ≤ ‖Z c‖) :
    1 / reserve L q ≤ dist (coord g Y id x) (Z x) := by
  have t := (s.bounds h e d p w u j).2
  rw [dist_comm,dist_eq_norm,div_le_iff₀ (one_pos.trans_le (reserve_one _ _)),reserve]
  have o := h.frame.floor d u.1 j v k w
  linarith only [o,mul_le_mul_of_nonneg_left t (zero_le_one.trans (cost_one le_rfl L)),
    norm_nonneg (Z x-coord g Y id x)]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
