module

public import MandelbrotArea.RescaleLifts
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Lifting a marked branch relative to the full family of earlier roots
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Growth
open scoped ComplexConjugate
variable {H : ℝ} {Q : ℝ → ℂ} {Z : List ℝ} {F : ℂ → ℂ} {S : Set ℂ}

open Complex (exp)
open Schottky Contacts
variable {Y Z W F G : ℂ → ℂ} {D H M η σ : ℝ}

variable {m₀ : Meeting}

@[expose] public def radiusLog (H : ℝ) (q : ℕ) :=
  4 * ‖turn q‖ * Punctures.cost H 1

public lemma radiusLog_nonneg (H : ℝ) (q : ℕ) : 0 ≤ radiusLog H q :=
  mul_nonneg (by positivity) (zero_le_one.trans (cost_one le_rfl H))

@[expose] public def Hits (m : Meeting) (q : ℕ) :=
  ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ x ∈ ball m.c m.R, m.g x = x → x ∈ I

public lemma limited_ratio (u : Hits m₀ q) (k : i < m₀.n) (d : Pull m₀.c m₀.R i Y) :
    Limited (fun z ↦ (m₀.g z-Y z)/(z-Y z)) m₀.c m₀.R q := by
  obtain ⟨I,b,l⟩ := u
  have f (z) (v : z ∈ ball m₀.c m₀.R) : m₀.g z ≠ Y z :=
    fun t ↦ depth_lt m₀.free v k le_rfl (d.ends _ v) (by rw [← t];exact m₀.last.ends _ v)
  have y (z) (v : z ∈ ball m₀.c m₀.R) := sub_ne_zero.mpr (d.ne m₀.free k z v).symm
  refine ⟨fun z t ↦ ((m₀.last.ana z t).sub (d.ana z t)).div
    (analyticAt_id.sub (d.ana z t)) (y z t),
    fun z v ↦ div_ne_zero (sub_ne_zero.mpr (f z v)) (y z v), I,b,?_⟩
  intro z t e
  exact l z t (sub_left_inj.mp ((div_eq_one_iff_eq (y z t)).mp e))

public lemma complete_of_hits (u : Hits m₀ q) : Complete m₀ (radiusLog m₀.H q) := by
  rintro _ ⟨i,k,v⟩
  obtain ⟨Y,d,rfl⟩ := Punctures.extend m₀.free (m₀.core.inside m₀.center) k.le v
  have h : (m₀.g m₀.a-Y m₀.a)/(m₀.a-Y m₀.a) = 1 := by
    rw [m₀.target,div_self (sub_ne_zero.mpr (d.ne m₀.free k _ (m₀.core.inside m₀.loc)).symm)]
  obtain ⟨F,e,p,w⟩ := lift_value (limited_ratio u k d) m₀.core m₀.loc h
  refine ⟨Y,F,⟨⟨i,k,d⟩,e,p,fun z b ↦ (w z b).2,?_⟩,rfl⟩
  intro z b
  have l := (div_eq_iff (sub_ne_zero.mpr (d.ne m₀.free k _ (m₀.core.inside b)).symm)).mp
    (w z b).1
  linear_combination -l

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
