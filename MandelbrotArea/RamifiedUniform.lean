module

public import MandelbrotArea.RamifiedExterior
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A uniform upper bound for the continuation radius of roots near zero
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public theorem uniform_gap (w : a ∉ M) (p : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c z : ℂ} {R : ℝ} {n : ℕ}, c ∈ M → 0 < n →
      dist c a + r ≤ R → Regular c z n R → δ ≤ ‖z‖ := by
  by_cases b : ‖a‖ ≤ 4
  · obtain ⟨u,y,e⟩ := outside_roots w b
    let T := (1+4/r)*(Real.log 5 - Real.log u)
    refine ⟨Real.exp (Real.log 5 - T),Real.exp_pos _,?_⟩
    intro c z R n s l m h
    have j := regular_le l h
    have v : a ∈ ball c R := mem_ball.mpr (by rw [dist_comm];linarith only [p,m])
    obtain ⟨f,t,rfl⟩ := h
    have k (x) (y : x ∈ ball c R) : f x ≠ 0 := t.simple_root l y
    have d (x) (y : x ∈ ball c R) : ‖f x‖ < 5 :=
      (bounded_root (parameter_bound s j y) (t.ends _ y)).trans_lt (by norm_num)
    have o := lower_norm t.ana k d v
    have z : 2*dist c a/(R-dist c a) ≤ 4/r := by
      have z : ‖c‖ ≤ 2 := critical_bound s 0
      have v' : 2*dist c a ≤ 4 := by linarith only [z,j,m,p]
      have j' : r ≤ R-dist c a := by linarith only [m]
      exact div_le_div₀ (by norm_num) v' p j'
    have g : Real.log 5 - Real.log ‖f c‖ ≤ T := o.trans (mul_le_mul
      (by linarith only [z]) (sub_le_sub_left (Real.log_le_log y (e l (t.ends _ v))) _)
      (sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (k a v)) (d a v).le)) (by positivity))
    rw [← Real.log_le_log_iff (Real.exp_pos _) (norm_pos_iff.mpr
      (k _ (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp v))))),Real.log_exp]
    linarith only [g]
  refine ⟨1,one_pos,?_⟩
  intro c z R n s l m h
  exact (b (parameter_bound s (regular_le l h) (mem_ball.mpr (by
    rw [dist_comm];linarith only [m,p])))).elim

@[expose] public def ApartOn (E : Set ℂ) (r : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {c z : ℂ} {R : ℝ} {n : ℕ}, c ∈ E → c ∈ M → 0 < n →
    infDist c Mᶜ + r ≤ R → Regular c z n R → δ ≤ ‖z‖

public theorem uniform (p : 0 < r) : ApartOn M r := by
  have cp : IsCompact M := by rw [M_eq_multibrot]; exact isCompact_multibrot
  refine cp.induction_on (p := fun E ↦ ApartOn E r) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro X Y b ⟨δ,y,h⟩
    exact ⟨δ,y,fun d ↦ h (b d)⟩
  · rintro X Y ⟨δ,y,h⟩ ⟨γ,z,g⟩
    refine ⟨min δ γ,lt_min y z,?_⟩
    rintro c x R n (d|d) t l m w
    · exact (min_le_left _ _).trans (h d t l m w)
    exact (min_le_right _ _).trans (g d t l m w)
  intro x _
  obtain ⟨a,w,m⟩ := (infDist_lt_iff (x := x) ReturnRatio.exterior).mp
    (lt_add_of_pos_right _ (by positivity : 0 < r/4))
  obtain ⟨δ,b,t⟩ := uniform_gap w (by positivity : 0 < r/4)
  refine ⟨ball x (r/4),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),δ,b,?_⟩
  intro c z R n u s l q h
  apply t s l _ h
  have o : infDist x Mᶜ ≤ infDist c Mᶜ + dist c x := by
    rw [dist_comm];exact infDist_le_infDist_add_dist
  linarith only [m,mem_ball.mp u,dist_triangle c x a,q,o]

end
end MandelbrotArea.Periods.Ramified
