module

public import MandelbrotArea.SurgeryAdaptiveProductMarked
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
# Displacement relative to every preceding precritical distance
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace AdaptiveProduct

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
open PrefixPacking MovingProduct

public theorem before (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → ∀ y, Earlier c (i+1+j) y →
      dist (W c) (critical i c) ≤ C * dist y c * ‖dyn c i‖ := by
  obtain ⟨C,k,v⟩ := marked (2*(1+2/δ)) b
  refine ⟨C,k,?_⟩
  intro c a R i j n W u y e
  have h := u.core p
  have r := u.positive
  have t : a ∈ ball c (dist a c + δ/2 * dist a c) :=
    mem_ball.mpr (lt_add_of_pos_right _ (by positivity))
  have l := h.inside (ball_subset_closedBall t)
  have q : Gap.Shielded c i B := fun x w z g ↦ u.scale z ⟨x,w.trans u.initial,g⟩
  have j' : Schottky.clear c R (i+(j+1)) := by
    rw [show i+(j+1)=i+1+j by omega];exact u.first
  have E : (quad a)^[i+(j+1)] a = 0 := by
    rw [← critical_eq,← critical_split,← u.contact]
    exact u.branch.ends _ l
  obtain ⟨Y,F,U⟩ := Punctures.extend j' l le_rfl E
  have M := v (x:=Y c) u.outside q (by omega : i < i+(j+1)) (by positivity) h j'
    ⟨Y,F,rfl,a,t,U⟩ y (by rw [show i+(j+1)=i+1+j by omega];exact e)
  have w : (quad c)^[i] (Y c) = W c :=
    (PrefixPacking.through F).unique u.branch j' (by omega) l
      (by rw [U,← critical_eq,u.contact]) (mem_ball_self u.pos)
  rwa [w] at M

public theorem displacement (p : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c a : ℂ} {R : ℝ} {i j n : ℕ} {W : ℂ → ℂ},
      ReturnAt c a R δ B i j n W → ∀ y, Earlier c (i+1+j) y →
      dist (follow W c) (critical (i+1) c) ≤ C * dist y c * ‖dyn c (i+1)‖ := by
  obtain ⟨K,k,t⟩ := MovingProduct.size p b
  obtain ⟨C,r,f⟩ := before p b
  refine ⟨C*K,one_le_mul_of_one_le_of_one_le r k,?_⟩
  intro c a R i j n W u y e
  have h := f u y e
  have m : ‖W c + critical i c‖ ≤ 2*K*‖critical i c‖ :=
    (norm_add_le _ _).trans (by
      linarith only [(t u).1,le_mul_of_one_le_left (norm_nonneg (critical i c)) k])
  rw [dist_eq_norm] at h
  have o : critical (i+1) c = (critical i c)^2+c := by
    rw [critical_eq,critical_eq,iterate_succ_apply',quad]
  rw [ShiftBridge.follow,quad,o,dist_eq_norm,add_sub_add_right_eq_sub,
    sq_sub_sq,norm_mul,critical_step]
  exact (mul_le_mul m h (norm_nonneg _) (by positivity)).trans_eq (by ring)

end AdaptiveProduct

end
end MandelbrotArea.Periods.Surgery
