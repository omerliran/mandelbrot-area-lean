module

public import MandelbrotArea.UniformReturn
public import MandelbrotArea.LocalCubicReturn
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
# Carving along one orbit with separation only in the open segment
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


/-- Follow a single orbit backwards as long as its intermediate
positions have fixed clearance from the critical value. -/
public theorem walking (d : Carve.Budget C) (p : 0 < R) (q : 0 < τ)
    (t : Expensive c R τ C i) (b : ‖critical n c‖ < R)
    (l : i ≤ n) (a : ∀ j < i, τ*R^2 ≤ dist (critical (n-j) c) c) :
    ∃ B f g, Account c R τ i B ∧ Balance R C B f ∧ Chart c R i f g ∧
      critical (n-i) c ∈ g '' disk := by
  induction i with
  | zero =>
    obtain ⟨f,h,m,e⟩ := Carve.start c p (singleton_subset_iff.mpr
      (mem_ball_zero_iff.mpr b))
    exact ⟨0,f,f,Account.zero _ _ _,Balance.initial h p e,h,
      by simpa only [Nat.sub_zero] using singleton_subset_iff.mp m⟩
  | succ i ih =>
    obtain ⟨B,f,g,b₀,r,h,m⟩ := ih (fun j h ↦ t j (by omega)) (by omega) (fun j y ↦ a j (by omega))
    have z : ∃ B f g, Account c R τ (i+1) B ∧ Balance R C B f ∧ Chart c R i f g ∧
        critical (n-i) c ∈ g '' disk ∧ c ∉ g '' disk := by
      by_cases u : c ∈ g '' disk
      · obtain ⟨v,y,e⟩ := u
        have H := r.lower d p b₀
        have S : MapsTo ((quad c)^[i]) {critical (n-i) c} (ball 0 R) := by
          rintro _ rfl
          rw [critical_eq,← iterate_add_apply,Nat.add_sub_of_le (by omega : i ≤ n),← critical_eq]
          exact mem_ball_zero_iff.mpr b
        have U := singleton_subset_iff.mp (h.inner H (singleton_subset_iff.mpr m) S)
        obtain ⟨z,w,F⟩ := U
        have j : Visit c R τ i f g v :=
          ⟨h,H,y,e,z,(mem_ball_zero_iff.mp w).le,by rw [F]; exact a i (by omega)⟩
        have P := t _ (by omega) _ _ _ j
        obtain ⟨Z,W⟩ := j.paid d p q P
        obtain ⟨φ,G⟩ := trim Z (mem_ball_zero_iff.mp y)
        refine ⟨_,_,_,b₀.add W,r.next d h p y e G P,h.carve G,?_,h.avoids G y e⟩
        rw [image_comp]
        exact image_mono G.central ⟨z,w,F⟩
      exact ⟨_,_,_,b₀.skip,r,h,m,u⟩
    obtain ⟨B,f,g,b₀,r,h,m,u⟩ := z
    have J : MapsTo (quad c) {critical (n-(i+1)) c} (g '' disk) := by
      rintro _ rfl
      rw [show n-i = n-(i+1)+1 by omega] at m
      exact m
    obtain ⟨φ,W,V⟩ := h.lift u isPreconnected_singleton J
    exact ⟨_,_,_,b₀,r,W,singleton_subset_iff.mp V⟩
end Trimmed

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
