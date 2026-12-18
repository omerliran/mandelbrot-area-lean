module

public import MandelbrotArea.SurgeryInducedBound
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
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
# Changing back to Euclidean derivative units near the critical value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

namespace Coordinates
variable (P : Coordinates T)

public lemma radius_lower (u : 0 < r) (k : ball x r ⊆ T) : r ≤ P.rad x := by
  have m := k (mem_ball_self u)
  have a := P.loc_analytic m
  have b := (P.bij x m).analytic
  have v : MapsTo (P.loc x) (ball x r) (closedBall (P.loc x x) 1) := by
    rw [P.loc_self m]
    exact fun _ t ↦ ball_subset_closedBall (P.loc_mem m (k t))
  have d := Complex.norm_deriv_le_div_of_mapsTo_ball
    ((a.mono k).differentiableOn) v u
  have j := (b _ (P.loc_mem m m)).differentiableAt.hasDerivAt.comp x
    (a x m).differentiableAt.hasDerivAt
  have t := j.unique ((hasDerivAt_id' x).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem (mem_ball_self u)).mono fun _ t ↦ P.apply_loc m (k t)))
  rw [P.loc_self m] at t
  have f := congrArg norm t
  rw [norm_mul,norm_one] at f
  have g := mul_le_mul_of_nonneg_left ((le_div_iff₀ u).mp d) (P.positive m).le
  rw [← mul_assoc,mul_one] at g
  change P.rad x * _ = _ at f
  rwa [f,one_mul] at g

public lemma quarter (m : x ∈ T) : ball x (P.rad x/4) ⊆ T := by
  have a := P.bij x m
  have b := koebe_quarter a.analytic a.bij.injOn
  rw [P.center _ m] at b
  exact b.trans a.bij.mapsTo.image_subset

public lemma nearby (m : x ∈ T) (d : dist y x ≤ P.rad x/8) :
    P.rad x/8 ≤ P.rad y := by
  apply P.radius_lower (by have := P.positive m; positivity)
  apply subset_trans _ (P.quarter m)
  intro z t
  exact mem_ball.mpr (by linarith only [dist_triangle z y x,mem_ball.mp t,d])

end Coordinates

public lemma critical_ball (c : ℂ) (p : 0 < r) (a : ball 0 r ⊆ S) :
    ball c (r^2) ⊆ quad c '' S := by
  intro y m
  obtain ⟨z,t⟩ := IsAlgClosed.exists_pow_nat_eq (y-c) (by decide : 0 < (2:ℕ))
  have f := mem_ball.mp m
  rw [dist_eq_norm,← t,norm_pow] at f
  exact ⟨z,a (mem_ball_zero_iff.mpr (by nlinarith)),by rw [quad,t,sub_add_cancel]⟩

end Induced

end
end MandelbrotArea.Periods.Surgery
