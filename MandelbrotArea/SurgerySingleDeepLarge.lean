module

public import MandelbrotArea.SurgerySingleDeepBand
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A precritical gap forces a large univalent disk on the shifted orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public lemma EmptyBand.large (e : EmptyBand c p m K) (s : c ∉ attracting)
    (a : 0 < A) (w : Low c A (p+m)) (x : 0 < dist (critical p c) c)
    (k : 2 ≤ K) (t : 0 < L) (v : 10^145*L ≤ K)
    (f : ∀ y, Earlier c (m/2) y → dist (critical p c) c ≤ K*dist y c) :
    Control c p m A (L*dist (critical p c) c) := by
  let R := Real.sqrt (L*dist (critical p c) c)
  let r := 8*10^6*R
  have b : 0 < R := Real.sqrt_pos.mpr (mul_pos t x)
  have d : R^2 = L*dist (critical p c) c := Real.sq_sqrt (by positivity)
  have z : 10^130*r^2 ≤ K*dist (critical p c) c := by
    unfold r
    linarith only [d,mul_le_mul_of_nonneg_right v x.le,sq_nonneg R]
  have u := e.half f z
  have y := u.control s (by unfold r;positivity) a w (by positivity : 0 < 2*R)
    x (by norm_num : (0:ℝ) < 1/2) (by norm_num) (e.away k) (by unfold r;linarith only)
    (fun j i h ↦ by
      have g := e.deep (u.simple s (by unfold r;positivity) i h) i z
      unfold r at g
      linarith only [g,b])
  rwa [show (1/2:ℝ)*(2*R) = R by ring,d] at y

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
