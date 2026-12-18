module

public import MandelbrotArea.SurgeryBlocksLast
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
# Expansion on the segment ending at a small critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

@[expose] public def price := 64+36*Gap.price

public lemma price_pos : 0 < price := by
  unfold price
  have := Gap.price_pos
  positivity

namespace Last
variable (h₀ : Last c i ℓ k r)
include h₀

public lemma origin (p : ‖critical i c‖ ≤ r/4) (l : ℓ = 0)
    (t : 0 < R) (b : R ≤ r/4) : Backward.Inverse c (critical i c) c i R := by
  refine land t (critical_eq _ _).symm ?_
  intro j u
  have d := dist_triangle (critical j c) (critical i c) 0
  rw [dist_zero_right,dist_zero_right] at d
  linarith only [h₀.first l j u,d,p,b]

public lemma slope (f : First c J r) (p : ‖critical i c‖ ≤ r/4) :
    1 ≤ price*r*‖mulAt c (critical ℓ c) k‖ := by
  have u := f.pos
  rcases eq_or_ne ℓ 0 with e|e
  · have z := SingleDeep.central f.outside (h₀.origin p e
      (norm_pos_iff.mpr (LocalSize.no_zero f.outside i)) p)
    have t := h₀.time
    rw [e,show critical 0 c = c from rfl,show k = i by omega]
    change 1 ≤ price*r*‖dyn c i‖
    unfold price
    linarith only [z,mul_le_mul_of_nonneg_right p (norm_nonneg (dyn c i)),
      mul_nonneg (mul_nonneg Gap.price_pos.le u.le) (norm_nonneg (dyn c i)),
      mul_nonneg u.le (norm_nonneg (dyn c i))]
  obtain ⟨ℓ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  have x : ‖critical ℓ c‖ ≤ r/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Gap.square_distance]
    exact h₀.close
  have b : quad c (critical ℓ c) = critical (ℓ+1) c := by
    rw [critical_eq,critical_eq,iterate_succ_apply']
  have v := (Gap.first_return (no_short_of_out f.outside (k+1)) (half_pos u) x
    (y:=critical i c) (by rw [iterate_succ_apply,b,h₀.end_eq])
    (by linarith only [u,p]) (fun j t ↦ by rw [iterate_succ_apply,b];exact h₀.other j t)).1
  rw [b] at v
  apply le_of_mul_le_mul_left _ u
  unfold price
  linarith only [v,p,mul_nonneg (sq_nonneg r) (norm_nonneg (mulAt c (critical (ℓ+1) c) k))]

end Last

end Blocks

end
end MandelbrotArea.Periods.Surgery
