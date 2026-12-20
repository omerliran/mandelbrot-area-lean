module

public import MandelbrotArea.SurgeryRootFloorShiftPreimages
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

/-!
# The complete locus of concentration
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

public lemma Past.action (H : Past c x Z) (t : ℤ) (n : ℕ) :
    path c x Z (t+n) = point c (path c x Z t) n := by
  induction n with
  | zero => simp [point]
  | succ n ih => rw [Nat.cast_add_one,← add_assoc,H.path_step,ih,point_step]

public lemma Past.injective (H : Past c x Z) (s : InfiniteReturns c) :
    Injective (path c x Z) := by
  have F (t u : ℤ) (v : t < u) : path c x Z t ≠ path c x Z u := by
    intro b
    have a := H.action t (u-t).toNat
    rw [show t+((u-t).toNat:ℤ) = u by omega,← b] at a
    exact no_periodic s (H.path_orbit t) (by omega) a.symm
  intro i j l
  rcases lt_trichotomy i j with k|k|k
  · exact (F i j k l).elim
  · exact k
  exact (F j i k l.symm).elim

/-- If concentration occurs at all, its locus is precisely one
full trajectory. Every predecessor on it is forced. -/
public theorem Past.locus (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) : {y | ¬Light c y} = range (path c x Z) := by
  refine Subset.antisymm (fun _ t ↦ H.all_heavy s h t) ?_
  rintro _ ⟨t,rfl⟩
  change ¬Light c (path c x Z t)
  induction t using Int.induction_on with
  | zero => exact h
  | succ i ih =>
    rw [H.path_step]
    exact fun l ↦ ih (Light.backward s l)
  | pred i ih =>
    intro j
    have l : ¬Light c (-(path c x Z (-(i:ℤ)-1))) := by
      intro w
      have f := j.both s w
      rw [← H.path_step,sub_add_cancel] at f
      exact ih f
    obtain ⟨u,v⟩ := H.all_heavy s h l
    have e : path c x Z (u+1) = path c x Z (-(i:ℤ)-1+1) := by
      rw [H.path_step,H.path_step,v]
      simp [quad]
    have g := add_right_cancel (H.injective s e)
    exact l (v ▸ (g.symm ▸ j))

end
end MandelbrotArea.Periods.Surgery.RootFloor
