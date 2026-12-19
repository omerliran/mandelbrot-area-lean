module

public import MandelbrotArea.RadialSumCandidateGridGrowth
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tracking a rounded orbit on a parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

variable {h : ℕ} {s₀ : State} {C : G}

public lemma G.double_error (p q : G) (h : ℕ) :
    ‖2*p.val h*q.val h-(p.mul h q).double.val h‖ ≤ radius h^2 := by
  rw [twice,mul_assoc,← mul_sub,norm_mul]
  norm_num
  linarith [round p q h]

public lemma norm_error {x y : ℂ} {r : ℝ} (d : ‖x-y‖ ≤ r) : ‖x‖ ≤ ‖y‖+r := by
  rw [← sub_le_iff_le_add']
  exact (norm_sub_norm_le x y).trans d

public lemma G.bound {p : G} (v : p.sq ≤ 9*L h ^ 2) :
    ‖p.val h‖ ≤ 3 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [G.norm_sq,div_le_iff₀ (pow_pos (pos h) _)]
  have a : (p.sq:ℝ) ≤ 9*(L h:ℝ)^2 := by exact_mod_cast v
  linarith

public lemma G.away {p : G} (v : L h ^ 2 ≤ H*p.sq) :
    1/10^6 ≤ ‖p.val h‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [G.norm_sq,le_div_iff₀ (pow_pos (pos h) _)]
  have a : (L h:ℝ)^2 ≤ (H:ℝ)*(p.sq:ℝ) := by exact_mod_cast v
  norm_num [H] at a
  linarith

public structure Stable (h n : ℕ) (C : G) (s₀ : State) : Prop where
  d : ‖s₀.d.val h‖ ≤ 8^n
  j : ‖s₀.j.val h‖ ≤ 8^n
  enclosed : Orbit.Enclosure (C.val h) (radius h) n (s₀.a.val h) (s₀.d.val h)
    (8^n*radius h) (64^n*radius h) (64^n*radius h^2) (‖s₀.j.val h‖+64^n*radius h)

public lemma start (h : ℕ) (C : G) : Stable h 0 C ⟨C,unit h,unit h⟩ := by
  have k := Orbit.initial (C.val h) (radius h)
  have r := small h
  constructor
  · simp [unit_val]
  · simp [unit_val]
  · simp only [unit_val,pow_zero,norm_one,one_mul]
    exact ⟨k.orbit,fun t a ↦ (k.param t a).trans r.le,
      fun t a ↦ (k.error t a).trans (sq_nonneg _),
      fun t a ↦ (k.dyn t a).trans (le_add_of_nonneg_right r.le),k.first⟩

private lemma advance_size {x' : ℂ} (h n : ℕ) (a : ‖z‖ ≤ 3) (b : ‖w‖ ≤ 8^n)
    (e : ‖2*z*w + c - x'‖ ≤ radius h^2) (t : ‖c‖ ≤ 1) :
    ‖x'‖ ≤ 8^(n+1) := by
  have k := norm_error (x:=x') (y:=2*z*w+c) ((norm_sub_rev _ _).trans_le e)
  have l : ‖2*z*w‖ ≤ 6*8^n := by
    rw [norm_mul,norm_mul]
    norm_num
    nlinarith [mul_le_mul a b (norm_nonneg _) (by norm_num)]
  have p := (norm_add_le (2*z*w) c).trans (add_le_add l t)
  rw [pow_succ (8:ℝ) n]
  linarith [radius_sq h,little h,base n]

private lemma advance_dyn (d : n ≤ h) (a : ‖z‖ ≤ 3) (b : ‖w‖ ≤ 8^n)
    (e : ‖2*z*w - c‖ ≤ radius h^2) :
    2*(‖z‖+8^n*radius h)*(‖w‖+64^n*radius h) ≤ ‖c‖+64^(n+1)*radius h := by
  have k := norm_error e
  rw [norm_mul,norm_mul] at k
  norm_num at k
  have g := d2 d ‖z‖ a
  have u : 0 ≤ 2*(8^n*radius h) := by have := small h; positivity
  linarith [mul_le_mul_of_nonneg_left b u]

public theorem advance (s : Stable h n C s₀) (d : n ≤ h)
    (u : L h ^ 2 ≤ H*s₀.a.sq) (v : s₀.a.sq ≤ 9*L h ^ 2) :
    Stable h (n+1) C (s₀.step h C) := by
  have a := G.bound v
  have y := G.away u
  have e : ‖s₀.a.val h^2 + C.val h - (s₀.step h C).a.val h‖ ≤ radius h^2 := by
    simp only [State.step,G.sum,add_sub_add_right_eq_sub,pow_two (s₀.a.val h)]
    linarith [s₀.a.round s₀.a h,sq_nonneg (radius h)]
  have f : ‖2*s₀.a.val h*s₀.d.val h + 1 - (s₀.step h C).d.val h‖ ≤ radius h^2 := by
    simp only [State.step,G.sum,unit_val,add_sub_add_right_eq_sub]
    exact s₀.a.double_error s₀.d h
  have j : ‖2*s₀.a.val h*s₀.j.val h - (s₀.step h C).j.val h‖ ≤ radius h^2 :=
    s₀.a.double_error s₀.j h
  refine ⟨advance_size _ n a s.d f (by norm_num),
    advance_size (c:=0) _ n a s.j (by simpa using j) (by norm_num),?_⟩
  exact Orbit.step s.enclosed (by linarith [tiny d]) le_rfl s.d e f (a2 d _ a)
    (d2 d _ a) (error_size h n _ a) (advance_dyn d a s.j j)

public theorem trajectory {t m : ℕ} (s : Stable h n C s₀) (d : n+m ≤ h)
    (u : run h C t s₀ m = true) :
    ∃ v, Stable h (n+m) C v ∧ v.good h t = true := by
  induction m generalizing s₀ n with
  | zero => exact ⟨s₀,s,u⟩
  | succ m ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at u
    have t := advance s (by omega) u.1.1 u.1.2
    rw [show n+m.succ = n+1+m by omega]
    exact ih t (by omega) u.2

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
