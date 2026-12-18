module

public import MandelbrotArea.SurgeryShiftBridgePath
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
# Derivative transport through the parameter bridge
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

public lemma enlarge (h : K ≤ B) (v : ι ≤ η) (t : 0 < d)
    (g : Crossing (Tube x U K η d) δ x w) :
    Crossing (Tube x U B ι d) δ x w := by
  have k : Tube x U K η d ⊆ Tube x U B ι d := fun _ u ↦
    ⟨u.1.trans (mul_le_mul_of_nonneg_right h t.le),
      fun y l ↦ (mul_le_mul_of_nonneg_right v t.le).trans (u.2 y l)⟩
  exact fun P a b ↦ g P a (fun _ m _ n ↦ b _ (k m) _ (k n))

public theorem transport (m : 0 ≤ L) (b : 0 < T) (H A : ℝ) (u : 0 < B) (q : ℕ) :
    ∃ C α : ℝ, 1 ≤ C ∧ 0 < α ∧ ∀ {p : MeetingAt} {J : ℕ} {M : ℝ},
      p.H = H → All p L → Displaced p T → p.c ∉ attracting →
      p.n < q*(J+1) → 0 < M → (∀ i ≤ p.n, M ≤ ‖dyn p.c i‖) →
      (∀ y, Earlier p.c J y → dist (p.g p.c) (p.Q p.c) ≤ B * dist y p.c) →
      ‖deriv ((quad p.c)^[p.n]) (p.Q p.c)‖ ≤ A*M →
      ‖deriv ((quad p.c)^[p.n]) (p.g p.c)‖ ≤ C*M ∧
      InjOn ((quad p.c)^[p.n]) (ball (p.g p.c) (α * dist (p.g p.c) (p.Q p.c))) := by
  obtain ⟨K,η,k,e,g⟩ := path m b H
  let ι := min (min 1 η / 2) (1/(10^126*B))
  have a : 0 < min 1 η := lt_min one_pos e
  have v : 0 < ι := lt_min (half_pos a) (by positivity)
  have t : 1 ≤ max K T := le_trans (by linarith only [k]) (le_max_left _ _)
  obtain ⟨C,α,c,r,h⟩ := flow t a (min_le_left _ _) v (min_le_left _ _) q A
  refine ⟨C,α,c,r,?_⟩
  intro p J M y w z s F P V Z X
  have D := dist_pos.mpr z.ne
  have i : dist (p.Q p.c) p.c ≤ max K T * dist (p.g p.c) (p.Q p.c) := by
    rw [dist_comm]
    exact z.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) D.le)
  refine h s F P V D ?_ i X z.ne (fun δ ε ↦
    enlarge (le_max_left _ _) (min_le_right _ _) D (g y w z δ ε))
  intro x l
  have d : 10^126*ι*B ≤ 1 := by
    rw [mul_comm ((10:ℝ)^126),mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact (mul_le_mul_of_nonneg_left (Z _ l) (by positivity : 0 ≤ 10^126*ι)).trans
    (by rw [← mul_assoc];exact mul_le_of_le_one_left dist_nonneg d)

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
