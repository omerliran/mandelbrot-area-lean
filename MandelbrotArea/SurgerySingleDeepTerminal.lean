module

public import MandelbrotArea.SurgerySingleDeepFreeZero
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
# Controlling a shifted near return in the presence of one critical value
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


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma free (p : 0 < R) (u : i < m) (h : ‖(quad c)^[i] z‖ + R ≤ r)
    (q : ∀ k ≤ j, 514*R < dist ((quad c)^[k] z) c * ‖dyn c j‖) :
    Free c z i R := by
  rintro k l g G b ⟨v,t,f⟩
  have a : R ≤ r := by linarith only [h,norm_nonneg ((quad c)^[i] z)]
  by_cases e : k = j
  · subst k
    obtain ⟨g',F,y⟩ := a₀.inverse p (by linarith only [a,a₀.pos])
    have d := Cascade.midpoint G F t (f.trans y.symm)
    rw [b,y] at d
    exact (q _ (by have := a₀.short; omega)).not_ge d
  have y := G.solves v t
  rw [f,← critical_eq] at y
  have n : dist (critical k c) ((quad c)^[i] z) < R := by
    rw [y,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp t)
  have d := dist_triangle (critical k c) ((quad c)^[i] z) 0
  rw [dist_zero_right,dist_zero_right] at d
  linarith only [h,n,d,a₀.other (l.trans_lt u) e]

public lemma terminal (p : 0 < R) (u : i < m) (l : 32*R ≤ r)
    (x : 0 < dist z c) (t : η ≤ 1)
    (b : ∀ y, Earlier c m y → η * dist z c ≤ dist z y)
    (q : ∀ k ≤ j, 514*(16*R) < dist ((quad c)^[k] z) c * ‖dyn c j‖) :
    η*R ≤ ‖(quad c)^[i] z‖ := by
  by_contra! e
  have a : ‖(quad c)^[i] z‖ < R := e.trans_le (mul_le_of_le_one_left p.le t)
  have f := a₀.free (by positivity : 0 < 16*R) u (by linarith only [l,a,p]) q
  obtain ⟨y,h,k⟩ := f.zero p rfl a
  rw [dist_comm y z] at k
  linarith only [k,mul_le_mul_of_nonneg_left (b y ⟨i,u,h⟩) p.le,
    mul_lt_mul_of_pos_right e x]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
