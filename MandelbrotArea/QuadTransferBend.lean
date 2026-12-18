module

public import MandelbrotArea.QuadTransferTangent
public import MandelbrotArea.ClearLifts
public import MandelbrotArea.PreSchwarzian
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
# Spatial curvature from the disk omitted by the earlier orbit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open Punctures

public lemma second (h : dyn c (n+1) ≠ 0) :
    deriv (deriv ((quad c)^[n])) c = dyn c n * bend c n := by
  induction n with
  | zero =>
    simp [bend,iterate_zero]
  | succ n ih =>
    have h' := regular_deriv h (show n+1 ≤ n+1+1 by omega)
    have r := regular_point h' le_rfl
    have a : AnalyticAt ℂ (quad c) ((quad c)^[n] c) :=
      (analyticAt_id.pow 2).add analyticAt_const
    have d : deriv (quad c) = fun z ↦ 2*z := funext fun z ↦ (quad_deriv c z).deriv
    have y : deriv (fun z : ℂ ↦ 2*z) = fun _ ↦ 2 :=
      funext fun z ↦ by simp
    rw [iterate_succ',Univalent.second_comp a (iterate_entire c n c (mem_univ _)),
      (state _ _ _).2.deriv,← critical_eq,ih h',d,y,dyn_succ,bend,bend,Finset.sum_range_succ]
    change 2 * dyn c n ^ 2 + _ = _
    field_simp
    ring

public theorem bend_bound (h : dyn c (n+1) ≠ 0) (p : 0 < R)
    (a : ∀ i < n, R ≤ ‖critical i c - critical n c‖) :
    ‖bend c n‖ * R ≤ 4 * ‖dyn c n‖ := by
  obtain ⟨g,l⟩ := Clear.lift p a
  have b := l.ana _ Charts.center_mem
  have j := iterate_entire c n (g 0) (mem_univ _)
  have t : (quad c)^[n] ∘ g =ᶠ[𝓝 0] Clear.target c n R :=
    mem_of_superset (ball_mem_nhds _ one_pos) l.solves
  have w := t.deriv.deriv_eq
  have e : deriv (Clear.target c n R) = fun _ ↦ (R:ℂ) := funext fun z ↦ by
    unfold Clear.target
    simpa only [mul_one] using
      (((hasDerivAt_id' z).const_mul (R:ℂ)).const_add (critical n c)).deriv
  rw [Univalent.second_comp j b,l.mark,(state _ _ _).2.deriv,second h,e,deriv_const'] at w
  have v := Univalent.bieberbach_ratio l.ana l.injective
  have o := regular_deriv h (Nat.le_succ n)
  have k := l.injective.deriv_ne_zero isOpen_ball Charts.center_mem b
  have m : deriv (deriv g) 0 / deriv g 0 = -(bend c n * deriv g 0) := by
    apply (div_eq_iff k).mpr
    apply mul_left_cancel₀ o
    change dyn c n * bend c n * deriv g 0 ^ 2 + dyn c n * deriv (deriv g) 0 = 0 at w
    linear_combination w
  rw [m,norm_neg,norm_mul] at v
  have s := congrArg norm l.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le] at s
  rw [← s,mul_left_comm,mul_comm 4]
  exact mul_le_mul_of_nonneg_left v (norm_nonneg _)

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
