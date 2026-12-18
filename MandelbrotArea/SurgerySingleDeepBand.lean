module

public import MandelbrotArea.SurgerySingleDeepNearby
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
# A gap of precritical radii forces an enlarged clearance scale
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


@[expose] public def EmptyBand (c : ℂ) (p m : ℕ) (K : ℝ) :=
  ∀ y, Earlier c m y → K*dist y c < dist (critical p c) c ∨
    K*dist (critical p c) c < dist y c

namespace EmptyBand
variable (h₀ : EmptyBand c p m K)
include h₀

public lemma away (k : 2 ≤ K) (y) (w : Earlier c m y) :
    1/2 * dist (critical p c) c ≤ dist (critical p c) y := by
  rcases h₀ _ w with v|v
  · linarith only [v,mul_le_mul_of_nonneg_right k (dist_nonneg (x:=y) (y:=c)),
      dist_triangle (critical p c) y c]
  linarith only [v,mul_le_mul_of_nonneg_right k (dist_nonneg (x:=critical p c) (y:=c)),
    dist_triangle y (critical p c) c,dist_comm y (critical p c),dist_nonneg (x:=critical p c) (y:=c)]

public lemma half (f : ∀ y, Earlier c (m/2) y → dist (critical p c) c ≤ K*dist y c)
    (w : 10^130*r^2 ≤ K*dist (critical p c) c) :
    Half c m r := by
  intro z y
  obtain ⟨i,l,t⟩ := y
  have d := (h₀ _ ⟨i,by omega,t⟩).resolve_left (f z ⟨i,l,t⟩).not_gt
  linarith only [d,w,sq_nonneg r]

public lemma deep (u : Simple c j m r) (l : j < m)
    (w : 10^130*r^2 ≤ K*dist (critical p c) c) :
    r ≤ dist (critical p c) c * ‖dyn c j‖ := by
  obtain ⟨z,y,t⟩ := u.nearby
  have e := (h₀ _ ⟨j,l,y⟩).resolve_right (by linarith only [w,t,sq_nonneg r])
  have d := u.root y
  apply le_of_sq_le_sq _ (by positivity)
  have b : 128*dist z c *r^2 ≤ dist (critical p c) c ^2 := by
    linarith only [mul_le_mul_of_nonneg_left w (dist_nonneg (x:=z) (y:=c)),
      mul_le_mul_of_nonneg_left e.le (dist_nonneg (x:=critical p c) (y:=c)),
      mul_nonneg (dist_nonneg (x:=z) (y:=c)) (sq_nonneg r)]
  linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg r),
    mul_le_mul_of_nonneg_right b (sq_nonneg ‖dyn c j‖)]

end EmptyBand

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
