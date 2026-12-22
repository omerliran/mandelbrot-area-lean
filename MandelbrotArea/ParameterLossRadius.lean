module

public import MandelbrotArea.ParameterLossAll
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# One-step control of the maximal capped window
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

@[expose] public def cap (n : ℕ) (c : ℂ) := min (1/4) (size n c)

public theorem positive (hc : c ∈ M) (n : ℕ) : 0 < cap n c := by
  have early : ∀ᶠ w in 𝓝 c, ∀ i ∈ Iic n, ‖critical i w‖ < 3 := by
    rw [eventually_all_finite (finite_Iic n)]
    intro i _
    exact (critical_entire i).continuous.norm.continuousAt.eventually
      (gt_mem_nhds ((critical_bound hc i).trans_lt (by norm_num)))
  obtain ⟨r,h,hb⟩ := Metric.mem_nhds_iff.mp early
  exact lt_min (by norm_num) (h.trans_le (Window.includes fun i b _ t ↦ (hb t i b).le))

public lemma cap_small (n : ℕ) (c : ℂ) : cap n c ≤ 1/4 := min_le_left _ _

public lemma cap_le (n : ℕ) (c : ℂ) : cap n c ≤ size n c := min_le_right _ _

public lemma half (hk : 0 < k) : (1/2:ℝ)^k ≤ 1/2 := by
  simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hk

public theorem shrink (hc : c ∈ M) (hk : 0 < k)
    (away : c ∉ enlarge (shell (n+1)) (scale k)) :
    cap n c*(1-(1/2:ℝ)^k) ≤ cap (n+1) c := by
  have h : 0 < 1-(1/2:ℝ)^k := by linarith [half hk]
  by_contra! bad
  obtain ⟨r,s,t⟩ := exists_between ((div_lt_iff₀ h).mpr bad)
  have rp := (div_pos (positive hc _) h).trans s
  have small := t.le.trans (cap_small _ _)
  have step := disk_step hc hk away rp small (fun _ hz ↦ Window.bounded
    ((mem_closedBall.mp hz).trans_lt (t.trans_le (cap_le _ _))) _ le_rfl)
  have v : r*(1-(1/2:ℝ)^k) ≤ r :=
    mul_le_of_le_one_right rp.le (sub_le_self _ (by positivity))
  apply ((div_lt_iff₀ h).mp s).not_ge
  apply le_min (v.trans small)
  apply Window.includes
  intro i hi y hy
  rcases Nat.eq_or_lt_of_le hi with e|l
  · subst i
    exact step y (ball_subset_closedBall hy)
  exact Window.bounded (((mem_ball.mp hy).trans_le v).trans
    (t.trans_le (cap_le _ _))) i (Nat.le_of_lt_succ l)
end Loss
end
end MandelbrotArea.Periods
