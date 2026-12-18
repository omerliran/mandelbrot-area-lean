module

public import MandelbrotArea.EqualMinimum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A uniform score bound for any fixed number of nearest centers of one period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Cluster
variable {G : ↑components} {I : Finset (↑components)} {d : ℝ}

@[expose] public def Bunch (c : ℂ) (H : ↑components) (δ : ℝ) (q : ℕ) :=
  ∃ I : Finset (↑components), H ∈ I ∧ Outer c (dist c (central H).val) I ∧
    SamePeriod c ((1+δ)*dist c (central H).val) (period H-1) q I

public theorem equal_estimate (q : ℕ) (p : 0 < δ) (w : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      Bunch c H δ q → ‖dyn c (period H)‖ ≤ A →
      dist c (central H).val * jac H ≤ C := by
  let L := 4/δ+2
  let B := 1+δ/2
  have b : 1 ≤ B := by unfold B; linarith
  have k := one_pos.trans_le b
  obtain ⟨K,v,h⟩ := minimum_exists q b (show 0 ≤ L by unfold L; positivity)
  let T := 2+K*A
  have y : 1 < T := by unfold T; linarith only [mul_pos v w]
  refine ⟨(2*B)^q * (Real.exp (2*Real.log T*(2/δ))*A),by positivity,?_⟩
  rintro c H s ⟨I,t,o,u⟩ e
  let n := period H-1
  have i : n+1 = period H := Nat.sub_add_cancel (period_pos H)
  let d := dist c (central H).val
  let r := B*d
  have j : 0 < d := center_dist_pos s H
  have a : d < r := lt_mul_of_one_lt_left j (by unfold B; linarith)
  have m : (central H).val ∈ ball c r := by rwa [mem_ball,dist_comm]
  have l : Core c ((1+δ)*d) r (δ*d/2) L := by
    refine ⟨by positivity,?_,?_⟩
    · unfold r B
      linarith
    unfold r L B
    field_simp
    linarith
  obtain ⟨g,f,eq⟩ := Cluster.remove s (n+1) I
  have U := h u s l o le_rfl ⟨_,ball_subset_closedBall m,(central_hit H).hit⟩ f eq
  have z : ‖g c‖ ≤ A := by
    have t := eq c
    rw [block_base s,one_mul,i] at t
    rwa [← t]
  have r' := compare_at_scale (L:=2/δ) (j.trans a) v y (fun _ _ ↦ f _) U
    ((mul_le_mul_of_nonneg_left z v.le).trans (show K*A ≤ T by unfold T; linarith)) m (by
      change d ≤ 2/δ*(r-d)
      unfold r B
      field_simp
      linarith)
  apply (u.center s o b t a.le f eq).trans
  exact mul_le_mul_of_nonneg_left (r'.trans
    (mul_le_mul_of_nonneg_left z (Real.exp_pos _).le)) (by positivity)

public theorem equal_coverage (s : c ∉ attracting) (q : ℕ) (p : 0 < δ) (w : 0 < A)
    (v : ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
      Bunch c H δ q ∧ ‖dyn c (period H)‖ ≤ A) : Ample c := by
  obtain ⟨C,t,h⟩ := equal_estimate q p w
  apply infinite_scores (show 0 < C^2 by positivity)
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨H,l,u,y⟩,d⟩ := (v.and_eventually m).exists
  exact l.not_gt (d H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) (h s u y) 2))

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
