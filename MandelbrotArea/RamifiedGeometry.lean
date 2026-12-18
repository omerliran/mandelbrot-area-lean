module

public import MandelbrotArea.RamifiedView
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
# Choosing the terminal disk using only the relative size of the empty disk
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

variable {δ T : ℝ}

public lemma select_scale (d : 0 < δ) (k : 0 < T) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {c a x : ℂ}, 0 < dist x a → dist c a = L*dist x a →
      3*dist x a ≤ δ*dist c a/2 ∧ 4*dist x a ≤ Marked.windowRadius (δ*dist c a/2) ∧
        ∀ y ∈ ball x (dist x a/8), y ≠ a ∧
          64*dist y a ≤ Marked.windowRadius (δ*dist c a) ∧
          dist c a ≤ 2*L*dist y a ∧ T*dist y a < δ*dist c a := by
  let M := Marked.windowRadius 1
  have m : 0 < M := Marked.window_pos one_pos
  let L := max 1 (max ((8+2*T)/δ) (128/(M*δ)))
  have h : 8+2*T ≤ δ*L :=
    (div_le_iff₀' d).mp ((le_max_left _ _).trans (le_max_right _ _))
  have v : 128 ≤ M*δ*L :=
    (div_le_iff₀' (mul_pos m d)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have l : 1 ≤ L := le_max_left _ _
  refine ⟨L,l,?_⟩
  intro c a x p e
  have y := mul_le_mul_of_nonneg_right h p.le
  have z := mul_le_mul_of_nonneg_right v p.le
  rw [e,window_factor,window_factor (δ*(L*dist x a))]
  change _ ∧ 4*dist x a ≤ M * _ ∧ ∀ y ∈ _, y ≠ _ ∧ 64*dist y a ≤ M * _ ∧ _
  refine ⟨by linarith only [y,p,mul_pos k p],by linarith only [z,p],?_⟩
  intro b w
  have a₀ := mem_ball.mp w
  have i : dist b a ≤ 2*dist x a :=
    (dist_triangle _ x _).trans (by linarith only [a₀,p])
  have j : dist x a ≤ 2*dist b a := by linarith only [a₀,p,dist_triangle_left x a b]
  refine ⟨dist_pos.mp (by linarith only [j,p]),by linarith only [i,z],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left j (one_pos.trans_le l).le]
  linarith only [mul_le_mul_of_nonneg_left i k.le,y,p]

public lemma exclude_low (d : 0 < δ) (s : c ∉ attracting) (t : 0 < dist c a)
    (u : clear a (δ*dist c a) q) (m : dist x a < δ*dist c a/2) :
    Outside x q (1/(32*((2/δ+1)+1))) := by
  have p := half_pos (mul_pos d t)
  have k : clear x (δ*dist c a/2) q :=
    fun _ v ↦ u _ (ball_subset_ball' (by linarith only [m]) v)
  apply Contraction.Carve.Clearance.exterior s k p (by positivity)
  refine (dist_triangle c a x).trans ?_
  rw [dist_comm a,add_mul,div_mul_eq_mul_div,one_mul]
  have v : 2*(δ*dist c a/2)/δ = dist c a := by field_simp
  linarith only [v,m]

end
end MandelbrotArea.Periods.Ramified
