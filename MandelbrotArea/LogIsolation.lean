module

public import MandelbrotArea.SpiralMotion
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Logarithmic isolation. No period enters the radius here.
The logarithm is normalized to vanish at the original center.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

variable {a c x t : ℂ} {r d : ℝ} {n i m : ℕ} {g : ℂ → ℂ}
variable {f H Y : ℂ → ℂ} {j : ℕ}

open Complex (exp)

@[expose] public def turning (a : ℂ) (g Y H : ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => fun s ↦ spiral g Y H (s.1+a) s.2
  | i+1 => fun s ↦ point g (i+1) (s.1+a)

lemma turn_left (a : ℂ) (g Y H : ℂ → ℂ) (i : ℕ) (t : ℂ) :
    turning a g Y H i (t,0) = point g i (t+a) := by
  cases i with
  | zero => simp [turning,spiral,point]
  | succ => rfl

lemma turn_fixed (e : g (x+a) = x+a) (v : H (x+a) = 0) (i : ℕ) (w : ℂ) :
    turning a g Y H i (x,w) = critical i (x+a) := by
  cases i with
  | zero => simp [turning,spiral,v,e,critical]
  | succ => exact meet e _

lemma turn_in {t : ℂ × ℂ} (ht : t ∈ bidisk r) (a : ℂ) : t.1+a ∈ ball a r := by
  simpa using (show ‖t.1‖ < r from mem_ball_zero_iff.mp ht.1)

namespace Pivot
variable (p : Pivot a r n g Y H)
include p

lemma turn_ana (u : i ≤ n) : AnalyticOnNhd ℂ (turning a g Y H i) (bidisk (safe r)) := by
  intro s hs
  have b := safe_sub p.pos (turn_in hs a)
  have l : AnalyticAt ℂ (fun z : ℂ × ℂ ↦ z.1+a) s := analyticAt_fst.add analyticAt_const
  cases i with
  | zero =>
    have y := (p.analytic _ b).comp_of_eq l rfl
    have j := (p.pull.ana _ b).comp_of_eq l rfl
    have k := (p.ana _ b).comp_of_eq l rfl
    exact y.add ((j.sub y).mul (analyticAt_snd.mul k).cexp)
  | succ i => exact ((marks p.pull u).ana _ b).comp_of_eq l rfl

lemma turn_bound (u : i ≤ n) (s) (hs : s ∈ bidisk (safe r)) :
    ‖turning a g Y H i s‖ ≤ 8 := by
  cases i with
  | zero => exact p.spiral_bound (turn_in hs a) (mem_ball_zero_iff.mp hs.2)
  | succ i => exact (p.control u (safe_sub p.pos (turn_in hs a))).trans (by norm_num)

lemma turn_apart (l : i < j) (u : j ≤ n) (s) (hs : s ∈ bidisk (safe r)) :
    turning a g Y H i s ≠ turning a g Y H j s := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => exact p.spiral_apart (turn_in hs a) (mem_ball_zero_iff.mp hs.2) l u
    | succ i => exact marks_apart p.free p.pull l u _ (safe_sub p.pos (turn_in hs a))

public theorem isolated (hc : c ∈ ball a (safe r)) (v : H c = 0) : a = c := by
  have e := p.trace (safe_sub p.pos hc)
  rw [v,Complex.exp_zero,mul_one,sub_left_inj] at e
  have k : Bridge a c (c-a) n (safe r) (turning a g Y H) := by
    refine ⟨safe_pos p.pos,by rwa [mem_ball_zero_iff,← dist_eq_norm],
      fun _ ↦ p.turn_ana,fun _ ↦ p.turn_bound,fun _ _ ↦ p.turn_apart,?_,?_,?_,?_⟩
    · intro t ht
      have := p.pos_n
      cases n with
      | zero => omega
      | succ n => exact p.pull.ends _ (safe_sub p.pos (turn_in ht a))
    · intro i _ w _
      simpa using turn_fixed (a := a) (g := g) (Y := Y) (H := H) (x := 0)
        (by simpa using p.base) (by simpa using p.zero) i w
    · intro i _ w _
      simpa using turn_fixed (a := a) (g := g) (Y := Y) (H := H) (x := c-a)
        (by simpa using e) (by simpa using v) i w
    · intro i hi t ht
      have b : t+a ∈ ball a (safe r) := by
        simpa using (show ‖t‖ < safe r from mem_ball_zero_iff.mp ht)
      rw [turn_left]
      simp only [turning,spiral,point_succ,one_mul,p.trace (safe_sub p.pos b)]
      ring
  exact k.rigid

end Pivot

end
end MandelbrotArea.Rigidity
