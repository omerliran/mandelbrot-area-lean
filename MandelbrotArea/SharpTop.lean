module

public import MandelbrotArea.SharpMachine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The sharp upper bound of a finite expression in polynomials and sine
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Sharp
noncomputable section

open PureZeta Explicit ArithmeticTerm LatticeTheta
variable {f : ℕ → ℕ} {S : ℝ}

@[expose] public def objective (p : MapsRows f) (x : Registers p → ℝ) (s : ℝ) : ℝ :=
  128 * (goal (x (pin p 1)) (x (pin p 2)) s - loss x (tests p))

public lemma bound (h : Below f S) (p : MapsRows f)
    (x : Registers p → ℝ) (u : ∀ i, 0 ≤ x i) (s : ℝ) : objective p x s ≤ S := by
  by_cases a : loss x (tests p) < 1
  · have t := loss_valid u a
    have b := (test_spec p _).mpr ⟨grid x,t,rfl⟩
    have d := h.bound (inputs p (grid x) 0)
    rw [← ratio_row b] at d
    refine le_trans ?_ d
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (loss_pos x (tests p))).trans (goal_bound (u _) (u _) s)) (by norm_num)
  have t := goal_le (u (pin p 1)) (u (pin p 2)) s
  exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 128)
    (sub_nonpos.mpr (t.trans (le_of_not_gt a)))).trans
    ((mass_pos f 0).trans (h.bound 0))

public lemma hit (h : Below f S) (d : S < 128) (p : MapsRows f) (n : ℕ) :
    ∃ (x : Registers p → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) ∧ objective p x s = mass f n := by
  obtain ⟨y,k,j⟩ := row h d n
  obtain ⟨a,v,e⟩ := (test_spec p y).mp k
  refine ⟨lattice a,((y 1:ℝ)+y 2+1)⁻¹,fun i ↦ Nat.cast_nonneg _,?_⟩
  unfold objective
  rw [loss_zero v,sub_zero]
  change 128*goal (inputs p a 1) (inputs p a 2) _ = _
  rw [e,goal_hit,ratio_row k,j]

public theorem sharp (h : Below f S) (d : S < 128) (p : MapsRows f) :
    IsLUB {r | ∃ (x : Registers p → ℝ) (s : ℝ), (∀ i, 0 ≤ x i) ∧ objective p x s = r} S := by
  constructor
  · rintro _ ⟨x,s,u,rfl⟩
    exact bound h p x u s
  intro b u
  exact le_of_tendsto h.limit (Eventually.of_forall (fun n ↦ u (hit h d p n)))

end
end MandelbrotArea.Sharp
