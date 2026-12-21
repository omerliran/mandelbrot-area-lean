module

public import MandelbrotArea.CubicCarvePair
public import MandelbrotArea.SurgeryRootFloorForwardCoverage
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

/-!
# A component or an early bounded return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Contraction Contraction.Carve Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
open MandelbrotArea.Univalent Univalent.Cut

namespace Trimmed

variable {c x y z v a b u : ℂ} {n i j k m q l : ℕ}
  {r R t s L C P M B A ε δ σ τ K : ℝ}
  {f g φ ψ : ℂ → ℂ}


/-- An initial interval can be tested using only bounded derivatives.
The conclusion is finite and requires no renormalization hypothesis. -/
public theorem component (b : ℕ) (k : 1 ≤ K) :
    ∃ U D : ℝ, K ≤ U ∧ 0 < D ∧ ∀ {c : ℂ} {n t : ℕ}, c ∉ attracting →
      n+1 ≤ b*t → ‖dyn c (n+1)‖ ≤ K →
      (∃ j < t, ‖critical j c‖ ≤ U*‖critical n c‖ ∧ ‖dyn c (j+1)‖ ≤ U) ∨
        ∃ H : ↑components, t < period H ∧ period H ≤ n+1 ∧ score c H ≤ D := by
  induction b generalizing K with
  | zero =>
    exact ⟨K,1,le_rfl,one_pos,fun _ e ↦ by simp at e⟩
  | succ b ih =>
    obtain ⟨T,D,q,d,H⟩ := Surgery.RootFloor.predecessor k
    have a : 1 ≤ (27/4)*T*K := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) q) k
    obtain ⟨V,W,v,w,G⟩ := ih a
    obtain ⟨U,_,J⟩ := pair (b+1) (Nat.succ_pos _) k q
    have Z : V ≤ V*T := le_mul_of_one_le_right (zero_le_one.trans (a.trans v)) q
    have Y : K ≤ V*T := le_trans ((le_mul_of_one_le_left (zero_le_one.trans k)
      (show 1 ≤ (27/4)*T by linarith only [q])).trans v) Z
    have y := Y.trans (le_max_right U _)
    refine ⟨max U (V*T),max D W,y,d.trans_le (le_max_left ..),?_⟩
    intro c n t s e E
    by_cases P : n < t
    · exact Or.inl ⟨n,P,le_mul_of_one_le_left (norm_nonneg _) (k.trans y),E.trans y⟩
    have t₀ : 0 < t := Nat.pos_of_mul_pos_left ((Nat.succ_pos _).trans_le e)
    rcases H s (by omega : 0 < n) E with ⟨F,g,f⟩|⟨i,l,X,_,B⟩
    · exact Or.inr ⟨F,by omega,g.le,f.trans (le_max_left ..)⟩
    by_cases Q : n-i ≤ t
    · obtain ⟨j,o,u,r⟩ := J s l e Q E X
      exact Or.inl ⟨j,o,u.trans (mul_le_mul_of_nonneg_right (le_max_left ..)
        (norm_nonneg _)),r.trans (le_max_left ..)⟩
    rw [Nat.succ_mul] at e
    rcases G s (by omega : i+1 ≤ b*t) B with ⟨j,o,u,r⟩|⟨F,o,u,r⟩
    · refine Or.inl ⟨j,o,?_,r.trans (Z.trans (le_max_right ..))⟩
      have g := mul_le_mul_of_nonneg_left X (zero_le_one.trans (a.trans v))
      rw [← mul_assoc] at g
      exact (u.trans g).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    exact Or.inr ⟨F,o,by omega,r.trans (le_max_right ..)⟩
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
