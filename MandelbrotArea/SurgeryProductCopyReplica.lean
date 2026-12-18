module

public import MandelbrotArea.SurgeryProductCopyLinear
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
# An expanding critical return followed by an accurately controlled copy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductCopy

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

public structure Replica (c : ℂ) (i h : ℕ) (B : ℝ) : Prop where
  large : B < ‖dyn c (h+1)‖
  domain : InjOn ((quad c)^[i]) (ball c (128*B*‖critical h c‖^2))
  slope : B*dist (dyn c (i+(h+1))) (dyn c i*dyn c (h+1)) ≤ ‖dyn c i*dyn c (h+1)‖
  displacement :
    B*‖critical (i+(h+1)) c-critical i c-dyn c i*critical h c^2‖ ≤
      ‖critical h c‖^2*‖dyn c i‖

public theorem replica (s : c ∉ attracting) (b : 1 ≤ B) (e : B < ‖dyn c (m+1)‖)
    (w : InjOn ((quad c)^[i]) (ball c (128*B*‖critical m c‖^2))) :
    Replica c i m B := by
  have d := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s m))
  obtain ⟨x,y⟩ := linear b d (Gap.square_distance c m) (iterate_entire c i) w
  have J : deriv ((quad c)^[i]) c = dyn c i := by rw [(state _ _ _).2.deriv];rfl
  have Y : (quad c)^[i] (critical (m+1) c) = critical (i+(m+1)) c := by
    rw [critical_eq,critical_eq,iterate_add_apply _ i (m+1)]
  have Q : critical (m+1) c-c = critical m c^2 := by
    rw [critical_eq,iterate_succ_apply',quad,add_sub_cancel_right,critical_eq]
  rw [J,dist_eq_norm] at x
  rw [Y,← critical_eq,J,Q] at y
  refine ⟨e,w,?_,y⟩
  rw [dyn_add,dist_eq_norm,← sub_mul,norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right x (norm_nonneg _)

public theorem Replica.orbit (s : c ∉ attracting) (h : Replica c i m B) (b : 1 ≤ B) :
    dist (critical (i+(m+1)) c) (critical i c) ≤ 2*(‖critical m c‖^2*‖dyn c i‖) ∧
      ‖dyn c (i+(m+1))‖ ≤ 2*(‖dyn c i‖*‖dyn c (m+1)‖) := by
  have u := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s m))
  have q : 8*dist (critical (m+1) c) c < 128*B*‖critical m c‖^2 := by
    rw [Gap.square_distance]
    linarith only [u,mul_le_mul_of_nonneg_right b u.le]
  obtain ⟨l,v⟩ := physical_growth ((iterate_entire c i).mono (subset_univ _)) h.domain q
  have J : deriv ((quad c)^[i]) c = dyn c i := by rw [(state _ _ _).2.deriv];rfl
  have Y : (quad c)^[i] (critical (m+1) c) = critical (i+(m+1)) c := by
    rw [critical_eq,critical_eq,iterate_add_apply _ i (m+1)]
  rw [Y,← critical_eq,J,Gap.square_distance,mul_assoc] at l
  rw [J] at v
  refine ⟨l,?_⟩
  rw [dyn_add,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right v (norm_nonneg _)

public lemma rate (s : c ∉ attracting) (l : j ≤ n)
    (y : Best c n i j L) (o : 1 ≤ L) (q : m ≤ j) (u : 1 ≤ T)
    (e : ‖critical m c‖ ≤ T*‖critical j c‖) :
    ∃ z ∈ zeros c n, dist z c*‖dyn c (m+1)‖ ≤ 256*T*‖critical m c‖^2 := by
  obtain ⟨Y,g⟩ := Span.nearest (proximity_pos s n) (gap_clear c n)
  have v := dist_pos.mpr (sub_ne_zero.mp (g.nonzero (mem_ball_self g.pos)))
  have p (z) (r : z ∈ ball c (dist (Y c) c)) : (quad c)^[m] z ≠ 0 :=
    fun f ↦ (mem_ball.mp r).not_ge (g.least z ⟨_,q.trans l,f⟩)
  have D := Span.free_slope v (one_pos.trans_le u) p (fun _ h ↦
    e.trans (mul_le_mul_of_nonneg_left (y.minimum s o (h.trans q)) (zero_le_one.trans u)))
    (le_of_eq (div_mul_cancel₀ (‖critical m c‖^2) v.ne').symm)
  rw [← mul_div_assoc,le_div_iff₀' v] at D
  exact ⟨_,g.member,D⟩

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
