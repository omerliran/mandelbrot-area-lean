module

public import MandelbrotArea.RescalePassageLift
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

/-!
# Separation of branches of logarithm after one disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public lemma backward (H M : ℝ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a x y : ℂ} {R r D : ℝ} {F G : ℂ → ℂ},
      Core a R r D H → AnalyticOnNhd ℂ F (ball a R) → AnalyticOnNhd ℂ G (ball a R) →
      ((∀ z ∈ ball a R, exp (F z) = exp (G z)) ∨
        (∀ z ∈ ball a R, exp (F z) ≠ exp (G z))) →
      x ∈ closedBall a r → y ∈ closedBall a r → ‖F x‖ ≤ M → ‖F y‖ ≤ M →
      dist (exp (F y)) (exp (G y)) < δ → dist (exp (F x)) (exp (G x)) < ε := by
  let K := max 1 (Real.exp M / ε)
  have k : 1 ≤ K := le_max_left _ _
  have t := one_pos.trans_le (cost_one k H)
  refine ⟨Real.exp (-M)/Punctures.cost H K,by positivity,?_⟩
  intro a x y R r D F G h u v j p q b d f
  rcases j with j|j
  · rwa [j x (h.inside p),dist_self]
  have W : Relative K (Punctures.cost H K)
      ‖exp (F x)-exp (G x)‖ ‖exp (F x)‖ ‖exp (F y)-exp (G y)‖ ‖exp (F y)‖ := by
    refine carry h p q k (u.cexp.fun_sub v.cexp) u.cexp
      (fun _ b ↦ sub_ne_zero.mpr (j _ b)) (fun _ _ ↦ Complex.exp_ne_zero _) ?_
    intro z _ l
    exact Complex.exp_ne_zero _ (sub_eq_self.mp l)
  by_contra! Y
  rw [dist_eq_norm] at Y f
  have L := W.lower (((pole_bounds b).2.1.trans
    ((div_le_iff₀ e).mp (show Real.exp M / ε ≤ K from le_max_right _ _))).trans
    (mul_le_mul_of_nonneg_left Y (zero_le_one.trans k)))
  exact ((lt_div_iff₀' t).mp f).not_ge ((pole_bounds d).1.trans L)

public lemma transport_close (H M : ℝ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a x y : ℂ} {R r D : ℝ} {F G : ℂ → ℂ},
      Core a R r D H → AnalyticOnNhd ℂ F (ball a R) → AnalyticOnNhd ℂ G (ball a R) →
      ((∀ z ∈ ball a R, exp (F z) = exp (G z)) ∨
        (∀ z ∈ ball a R, exp (F z) ≠ exp (G z))) →
      x ∈ closedBall a r → y ∈ closedBall a r →
      (∀ t ∈ closedBall a r, ‖F t‖ ≤ M) → (∀ t ∈ closedBall a r, ‖G t‖ ≤ M) →
      (dist (exp (F x)) (exp (G x)) < ε → dist (F x) (G x) ≤ 1) →
      dist (exp (F y)) (exp (G y)) < δ → dist (F y) (G y) ≤ 1 := by
  obtain ⟨δ,p,W⟩ := backward H M (lt_min e (show 0 < Real.exp (-M)/4 by positivity))
  refine ⟨δ,p,?_⟩
  intro a x y R r D F G h u v j k q b d t g
  have V (z) (m : z ∈ closedBall a r) :=
    lt_min_iff.mp (W h u v j m q (b _ m) (b _ q) g)
  by_contra! o
  have C : closedBall a r ⊆ ball a R := fun _ w ↦ h.inside w
  obtain ⟨z,Y,E⟩ := (convex_closedBall a r).isPreconnected.intermediate_value
    (f:=fun z ↦ dist (F z) (G z)) k q
    (by simp only [dist_eq_norm];exact ((u.continuousOn.mono C).sub (v.continuousOn.mono C)).norm)
    (show 1 ∈ Icc (dist (F x) (G x)) (dist (F y) (G y)) from
      ⟨t (V _ k).1,o.le⟩)
  change dist (F z) (G z) = 1 at E
  exact (same (by rw [E];norm_num : dist (F z) (G z) ≤ 2) (d _ Y) (V _ Y).2).ne E

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
