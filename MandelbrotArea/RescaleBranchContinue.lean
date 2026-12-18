module

public import MandelbrotArea.RescaleBranchStrict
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

/-!
# Continuing the phase inequalities along an arbitrary connected set
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Branch
open Powers
variable {C L : ℝ}

public theorem constant (k : IsPreconnected U) (x : c ∈ U) (y : a ∈ U)
    (b : 0 < C) (u : ∀ t ∈ U, ContinuousAt f t) (p : ∀ t ∈ U, f t ≠ 0)
    (g : ∀ t ∈ U, (quad t)^[n+1] (f t) = 0)
    (s : ∀ t ∈ U, Spaced t (f t) n (20000*C))
    (m : ∀ t ∈ U, 2*‖mulAt t (f t) (n+1)‖ < C) :
    Good c (f c) n C → Good a (f a) n C := by
  have w (t : ℂ) (v : t ∈ U) :
      ∀ᶠ z in 𝓝 t, Good t (f t) n C ↔ Good z (f z) n C := by
    have d : ContinuousAt (fun z ↦ ‖dyn z n‖*‖f z‖) t :=
      (dyn_analytic t n).continuousAt.norm.mul (u t v).norm
    have l : ContinuousAt (fun z ↦ C*‖f z‖) t := continuousAt_const.mul (u t v).norm
    have j : ContinuousAt (fun z ↦ 8000*C*‖f z‖) t := continuousAt_const.mul (u t v).norm
    have o (i : ℕ) := (critical_entire i).continuous.continuousAt.norm (a:=t)
    by_cases r : Good t (f t) n C
    · obtain ⟨r₁,r₂,r₃⟩ := r.strict (norm_pos_iff.mpr (p t v)) b (g t v) (m t v) (s t v)
      have e : ∀ᶠ z in 𝓝 t, ∀ i < n, 8000*C*‖f z‖ < ‖critical i z‖ :=
        (eventually_all_finite (finite_Iio n)).mpr fun i a ↦ j.eventually_lt (o i) (r₃ i a)
      filter_upwards [d.eventually_lt continuousAt_const r₁,(o n).eventually_lt l r₂,e]
        with z t₁ t₂ t₃
      exact iff_of_true r ⟨t₁.le,t₂.le,fun i a ↦ (t₃ i a).le⟩
    by_cases t₁ : ‖dyn t n‖*‖f t‖ ≤ C
    · by_cases t₂ : ‖critical n t‖ ≤ C*‖f t‖
      · have a : ¬ ∀ i < n, 8000*C*‖f t‖ ≤ ‖critical i t‖ := fun t₃ ↦ r ⟨t₁,t₂,t₃⟩
        push Not at a
        obtain ⟨i,q,e⟩ := a
        filter_upwards [(o i).eventually_lt j e] with z t₃
        exact iff_of_false r fun u ↦ t₃.not_ge (u.earlier _ q)
      filter_upwards [l.eventually_lt (o n) (lt_of_not_ge t₂)] with z e
      exact iff_of_false r fun u ↦ e.not_ge u.last
    filter_upwards [continuousAt_const.eventually_lt d (lt_of_not_ge t₁)] with z e
    exact iff_of_false r fun u ↦ e.not_ge u.derivative
  have i := k.induction₂ (fun t z ↦ Good t (f t) n C ↔ Good z (f z) n C)
    (fun t v ↦ (w t v).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ i j ↦ i.trans j) (fun _ _ _ _ i ↦ i.symm) x y
  exact i.mp

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
