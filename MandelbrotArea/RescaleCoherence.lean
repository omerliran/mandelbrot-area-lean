module

public import MandelbrotArea.RescaleSmallLog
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
# Coherence from a single earlier obstacle near the marks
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

@[expose] public def meshSize (M H : ℝ) := 1/(2 * fee M H * (fee M H + 1))

public lemma meshSize_pos (a : 0 ≤ M) (H : ℝ) : 0 < meshSize M H := by
  unfold meshSize
  have t := one_pos.trans (fee_large (H:=H) a)
  positivity

@[expose] public def Anchor (m : Meeting) (M : ℝ) :=
  ∃ Z G, Strand m M Z G ∧ dist (Z m.c) m.c ≤ 2*dist (m.g m.c) m.c

namespace Strand
variable (hY : Strand m₀ M Y F)
include hY

public lemma at_zero (a : Anchor m₀ M)
    (v : dist (exp (F m₀.c)) 1 ≤ (fee M m₀.H + 1)*meshSize M m₀.H) :
    dist (F m₀.c) 0 < 1/2 := by
  obtain ⟨Z,G,t,j⟩ := a
  have r := (norm_nonneg _).trans (hY.bound _ m₀.center)
  have o := one_pos.trans (fee_large (H:=m₀.H) r)
  have e : 2*fee M m₀.H * dist (exp (F m₀.c)) 1 ≤ 1 :=
    (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 2*fee M m₀.H)).trans_eq
      (by unfold meshSize;field_simp)
  apply hY.away_log t
  rw [← hY.weight m₀.center] at j
  linarith only [mul_le_mul_of_nonneg_left j o.le,
    mul_le_mul_of_nonneg_right e (dist_nonneg (x:=Y m₀.c) (y:=m₀.c))]

public lemma match_logs (hZ : Strand m₀ M Z G) (a : Anchor m₀ M)
    (v : dist (exp (F m₀.c)) (exp (G m₀.c)) < meshSize M m₀.H) :
    dist (F m₀.c) (G m₀.c) ≤ 1 := by
  have r := (norm_nonneg _).trans (hY.bound _ m₀.center)
  have o := one_pos.trans (fee_large (H:=m₀.H) r)
  rcases le_or_gt (dist (exp (G m₀.c)) 1) (fee M m₀.H*meshSize M m₀.H) with t|t
  · have g := hY.at_zero a (by
      linarith only [v,t,
                 dist_triangle (exp (F m₀.c)) (exp (G m₀.c)) 1])
    have k := hZ.at_zero a (by linarith only [t,meshSize_pos r m₀.H])
    linarith only [g,k,dist_triangle_right (F m₀.c) (G m₀.c) 0]
  have h : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) m₀.c := by
    have d := (mul_lt_mul_of_pos_left v o).trans t
    apply le_of_mul_le_mul_left _ ((mul_nonneg o.le dist_nonneg).trans_lt d)
    linarith only [mul_le_mul_of_nonneg_right d.le (dist_nonneg (x:=Y m₀.c) (y:=m₀.c)),
      congrArg (fun u : ℝ ↦ fee M m₀.H * u) (hY.transfer hZ m₀.center)]
  linarith only [hY.near_log hZ h]

end Strand

end Growth

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
