module

public import MandelbrotArea.RamifiedFixedImages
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
# Smallness on fixed fractions of a continuation disk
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

variable {η δ : ℝ}

public theorem inner_small (v : 0 < η) (d : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ ∀ {c x : ℂ} {n : ℕ} {R : ℝ} {g},
      c ∈ M → 0 < n → Pull c R n g → dist x c ≤ (1-δ)*R →
      0 < R → ‖g c‖ < b → ‖g x‖ < η := by
  let C := 1+2/δ
  let a := Real.log 5 - C*(Real.log 5 - Real.log η)
  refine ⟨Real.exp a,Real.exp_pos _,?_⟩
  intro c x n R g s p h t r k
  rw [dist_comm] at t
  have m : dist c x < R := by linarith only [t,mul_pos d r]
  have z : x ∈ ball c R := mem_ball.mpr (by rwa [dist_comm])
  have b (x) (y : x ∈ ball c R) : g x ≠ 0 := h.simple_root p y
  have l (x) (y : x ∈ ball c R) : ‖g x‖ < 5 :=
    (bounded_root (parameter_bound s (regular_le p ⟨g,h,rfl⟩) y)
      (h.ends _ y)).trans_lt (by norm_num)
  have e := lower_norm h.ana b l z
  have i : 1 + 2*dist c x / (R - dist c x) ≤ C := by
    unfold C
    rw [add_le_add_iff_left,div_le_div_iff₀ (sub_pos.mpr m) d]
    linarith only [t,mul_le_mul_of_nonneg_left m.le d.le]
  by_contra! o
  have j := Real.log_le_log v o
  have r₀ := Real.log_le_log (norm_pos_iff.mpr (b x z)) (l x z).le
  have r₁ : 0 < C := by unfold C; positivity
  have b' := norm_pos_iff.mpr (b c (mem_ball_self r))
  rw [← Real.log_lt_log_iff b' (Real.exp_pos _),Real.log_exp] at k
  unfold a at k
  linarith only [e,k,mul_le_mul_of_nonneg_right i (sub_nonneg.mpr r₀),
    mul_le_mul_of_nonneg_left j r₁.le]

public theorem deep_images (l : 0 < j) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ {c z x : ℂ} {n : ℕ},
      InfiniteReturns c → 0 < n → (quad c)^[n] z = 0 → ‖z‖ < b →
      dist x c < (1-δ)*reach c z n →
      ∃ R g, Pull c R n g ∧ g c = z ∧ x ∈ ball c R ∧ η < ‖(quad x)^[j] (g x)‖ := by
  obtain ⟨η,t,_,h⟩ := fixed_images l
  refine ⟨η,t,?_⟩
  intro δ d
  obtain ⟨b,p,m⟩ := inner_small t (half_pos d)
  obtain ⟨v,r,o⟩ := uniform_reach t
  refine ⟨min b v,lt_min p r,?_⟩
  intro c z x n s k e w y
  obtain ⟨w₀,w₁⟩ := lt_min_iff.mp w
  have a := positive s k e
  have d' : 0 < 1-δ/2 := by
    have := pos_of_mul_pos_left (dist_nonneg.trans_lt y) a.le
    linarith
  have i : dist x c/(1-δ/2) < reach c z n := by
    rw [div_lt_iff₀' d']
    linarith only [y,mul_pos d a]
  obtain ⟨R,L,E⟩ := exists_between i
  have A := div_lt_iff₀' d' |>.mp L
  have R₀ := pos_of_mul_pos_right (dist_nonneg.trans_lt A) d'.le
  have x₀ : x ∈ ball c R := mem_ball.mpr (by linarith only [A,mul_pos d R₀])
  obtain ⟨g,g₀,g₁⟩ := regular_of_lt s k e E
  have Q := o s.exceptional_mem k e w₁
  rw [Real.dist_eq,abs_lt] at Q
  exact ⟨R,g,g₀,g₁,x₀,h s.exceptional_mem
    (parameter_bound s.exceptional_mem.1 (regular_le k ⟨g,g₀,g₁⟩) x₀)
    (by rw [dist_comm]; linarith only [mem_ball.mp x₀,E,Q.2])
    (m s.exceptional_mem.1 k g₀ A.le R₀ (by rwa [g₁]))⟩

end
end MandelbrotArea.Periods.Ramified
