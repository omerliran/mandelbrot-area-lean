module

public import MandelbrotArea.SurgerySingleDeepCentral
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
# A single short return followed by a cleared orbit segment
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


public structure Simple (c : ℂ) (j m : ℕ) (r : ℝ) : Prop where
  outside : c ∉ attracting
  pos : 0 < r
  short : m ≤ 2*j+1
  prior : ∀ i < j, 32*r ≤ ‖critical i c‖
  late : ∀ i, i+(j+1) < m → r ≤ ‖(quad c)^[i] (critical (j+1) c)‖
  deep : ‖critical j c‖ ≤ r

namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma near : dist (critical (j+1) c) c ≤ r^2 := by
  rw [Gap.square_distance]
  exact pow_le_pow_left₀ (norm_nonneg _) a₀.deep _

public lemma other (l : i < m) (b : i ≠ j) : r ≤ ‖critical i c‖ := by
  rcases lt_or_gt_of_ne b with t|t
  · linarith only [a₀.prior _ t,a₀.pos]
  have e := a₀.late (i-(j+1)) (by omega)
  rwa [critical_eq,← iterate_add_apply,Nat.sub_add_cancel t,← critical_eq] at e

public lemma inverse (p : 0 < R) (b : R ≤ 16*r) :
    Backward.Inverse c (critical j c) c j R := by
  refine land p (critical_eq j c).symm ?_
  intro i l
  have v := dist_triangle (critical i c) (critical j c) 0
  rw [dist_zero_right,dist_zero_right] at v
  linarith only [a₀.prior _ l,a₀.deep,v,b,a₀.pos]

public lemma floor : 1 ≤ 64*‖critical j c‖*‖dyn c j‖ :=
  central a₀.outside (a₀.inverse (norm_pos_iff.mpr (LocalSize.no_zero a₀.outside _))
    (by linarith only [a₀.pos,a₀.deep]))

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
