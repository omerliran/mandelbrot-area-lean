module

public import MandelbrotArea.SurgerySingleDeepControl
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
# Derivative control from clearance at both ends of a short segment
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

public theorem control (a : 0 < A) (w : Low c A (p+m))
    (u : 0 < R) (x : 0 < dist (critical p c) c) (v : 0 < η) (t : η ≤ 1)
    (l : j < m) (b : ∀ y, Earlier c m y → η * dist (critical p c) c ≤ dist (critical p c) y)
    (d : 10^6*R ≤ η^2*r) (y : 10^4*R ≤ dist (critical p c) c * ‖dyn c j‖) :
    Control c p m A ((η*R)^2) := by
  have h : (η*R)^2 ≤ r^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [d,u,mul_le_of_le_one_left a₀.pos.le (pow_le_one₀ v.le t (n:=2)),
      mul_le_of_le_one_left u.le t]
  have z (i) (e : i < m) : (η*R)^2 ≤ ‖(quad c)^[i] (critical p c)‖^2 :=
    pow_le_pow_left₀ (mul_nonneg v.le u.le) (a₀.clear u e x v t l.le b d y) _
  by_cases k : dist (critical (j+1) c) c ≤ (η*R)^2/4
  · have M := norm_pos_iff.mpr (no_short_of_out a₀.outside (p+m)).nonzero
    apply from_free a₀.outside a (by positivity)
    refine a₀.exit l (by positivity) h (by positivity) ?_ k z
    intro i e
    rw [div_le_iff₀ a,mul_comm]
    exact w i (by omega)
  apply from_separated a₀.outside a (by positivity) x w
  refine ⟨?_,fun i e ↦ by linarith only [z i e,sq_nonneg (η*R)]⟩
  intro i e
  by_cases f : i = j
  · subst i
    rw [Gap.square_distance] at k
    exact (not_le.mp k).le
  linarith only [h,pow_le_pow_left₀ a₀.pos.le (a₀.other e f) 2,sq_nonneg (η*R)]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
