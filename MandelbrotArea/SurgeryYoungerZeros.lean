module

public import MandelbrotArea.SurgeryYoungerOnly
public import MandelbrotArea.RimReturnGapLocalScale
public import MandelbrotArea.CenterGains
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
# A finite Blaschke bound within a parameter disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Younger

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}


open LocalSize

public theorem zeros_bound (p : 0 < R) (E : Finset ℂ) (u : AnalyticOnNhd ℂ f (closedBall c R))
    (b : ∀ z ∈ sphere c R, ‖f z‖ ≤ B) (e : ∀ z ∈ E, f z = 0) :
    ‖f c‖ ≤ B * ∏ z ∈ E, (dist c z/R) := by
  classical
  induction E using Finset.induction_on generalizing f B with
  | empty =>
    rw [Finset.prod_empty,mul_one]
    rw [← closure_ball c p.ne'] at u
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      u.differentiableOn.diffContOnCl ?_ (subset_closure (mem_ball_self p))
    rwa [frontier_ball _ p.ne']
  | @insert a E j ih =>
    let g := fun z ↦ LocalSize.flip c a R z * dslope f a z
    have h : AnalyticOnNhd ℂ g (closedBall c R) := by
      intro z v
      have w : AnalyticAt ℂ (LocalSize.flip c a R) z :=
        analyticAt_const.sub (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))
      exact w.mul (u z v).dslope
    have m (z) : f z = (z-a)*dslope f a z := by
      have w := sub_smul_dslope f a z
      rw [smul_eq_mul,e _ (Finset.mem_insert_self a E),sub_zero] at w
      exact w.symm
    have t (z) (v : z ∈ sphere c R) : ‖g z‖ ≤ R*B := by
      have w := mul_le_mul_of_nonneg_left (b _ v) p.le
      rw [m,norm_mul,← dist_eq_norm] at w
      unfold g
      rw [norm_mul,on_sphere v,mul_assoc]
      exact w
    have y (z) (v : z ∈ E) : g z = 0 := by
      have w := e _ (Finset.mem_insert_of_mem v)
      rw [m] at w
      have l : z ≠ a := fun q ↦ j (q ▸ v)
      unfold g
      rw [(mul_eq_zero.mp w).resolve_left (sub_ne_zero.mpr l),mul_zero]
    have k := ih h t y
    have l : ‖LocalSize.flip c a R c‖ = R^2 := by
      rw [LocalSize.flip,sub_self,mul_zero,sub_zero,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg p.le]
    unfold g at k
    rw [norm_mul,l] at k
    rw [Finset.prod_insert j,m,norm_mul,← dist_eq_norm]
    field_simp
    apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left k (dist_nonneg (x:=c) (y:=a))]

end Younger

end
end MandelbrotArea.Periods.Surgery
