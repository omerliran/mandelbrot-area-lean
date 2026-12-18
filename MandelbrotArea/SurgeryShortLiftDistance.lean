module

public import MandelbrotArea.SurgeryProductLeapAlternative
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# A cost for the loss at the rim of an inverse disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShortLift

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct

public lemma radius (G : Pullback c y i R g) (l : v ∈ disk) (e : g v = c) :
    dist (critical i c) y = R*‖v‖ := by
  have h := G.solves _ l
  rw [e,← critical_eq] at h
  rw [h,dist_eq_norm,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg G.pos.le]

public lemma distance (G : Pullback c y i R g) (l : v ∈ disk) (e : g v = c)
    (u : ‖w‖ < 1/8) :
    (R-dist (critical i c) y)*‖dyn c i‖*dist (g w) c ≤ 4*R^2 := by
  have p := G.pos
  obtain ⟨h,a⟩ := Univalent.reverse_growth G.ana G.inj (mem_ball_zero_iff.mp l)
  have f := mem_ball_zero_iff.mp l
  have t := G.slope l
  rw [e] at t
  change ‖dyn c i‖ * ‖deriv g v‖ = R at t
  rw [← dist_eq_norm,e] at h
  have z := (physical_growth G.ana G.inj
    (by rw [dist_zero_right];linarith only [u] : 8*dist w 0 < 1)).1
  rw [dist_zero_right] at z
  have d : dist (g w) (g 0) ≤ ‖deriv g 0‖/4 := by
    linarith only [z,mul_le_mul_of_nonneg_right u.le (norm_nonneg (deriv g 0))]
  have r : (1-‖v‖)*dist (g w) c ≤ 4*‖deriv g v‖ := by
    linarith only [h,a,mul_le_mul_of_nonneg_left
      ((dist_triangle (g w) (g 0) c).trans (add_le_add_left d _))
      (sub_nonneg.mpr f.le)]
  rw [radius G l e]
  linarith only [mul_le_mul_of_nonneg_left r (mul_nonneg p.le (norm_nonneg (dyn c i))),
    congrArg (· * R) t]

end ShortLift

end
end MandelbrotArea.Periods.Surgery
