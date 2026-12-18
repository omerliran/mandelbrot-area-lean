module

public import MandelbrotArea.SurgeryHalfProductMinimum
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
# One further quadratic step from any leg avoiding zero
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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

public lemma square (c z : ℂ) : InjOn (quad c) (ball z ‖z‖) := by
  intro x u y v h
  rw [quad,quad,add_left_inj,sq_eq_sq_iff_eq_or_eq_neg] at h
  rcases h with r|r
  · exact r
  have b := dist_triangle z y (-z)
  rw [dist_comm z y,dist_eq_norm z (-z),dist_eq_norm y (-z),sub_neg_eq_add,sub_neg_eq_add] at b
  have j : dist x z = ‖y+z‖ := by
    rw [r,dist_eq_norm,show -y-z = -(y+z) by ring,norm_neg]
  linarith only [j,mem_ball.mp u,mem_ball.mp v,b,
    show ‖z+z‖ = 2*‖z‖ by rw [← two_mul,norm_mul,Complex.norm_two]]

@[expose] public def small (ι C : ℝ) := min (ι/16) (ι/(4*C)/(2*C))

public theorem next (s : c ∉ attracting) (p : 0 < ι) (v : 0 < d)
    (u : 0 < C) (h : Leg ((quad c)^[m]) c x {z | Earlier c 1 z} C ι d) :
    InjOn ((quad c)^[m+1]) (ball x (small ι C*d)) := by
  have f := iterate_entire c m
  have j : ‖deriv ((quad c)^[m]) c‖ = ‖dyn c m‖ := by rw [(state _ _ _).2.deriv];rfl
  have b := (h.tube f p v u).2 0 (show Earlier c 1 0 from ⟨0,by decide,rfl⟩)
  rw [dist_zero_right] at b
  have q : 0 < ‖deriv ((quad c)^[m]) c‖ := by
    rw [j]
    exact norm_pos_iff.mpr (no_short_of_out s m).nonzero
  rw [iterate_succ']
  exact h.combine f p v u q ((square c _).mono (ball_subset_ball b))

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
