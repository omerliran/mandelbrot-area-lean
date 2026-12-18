module

public import MandelbrotArea.ExteriorLifts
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
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A linear upper bound for exterior chain lengths

Connecting each preimage of 5 to 5 costs a fixed number of steps.
Lifting those chains gives a linear cost for every depth. Arbitrary
finite sets of escaping targets change only the additive constant.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


variable {L N n i j k m : ℕ} {w : ℕ → ℂ}

open Julia Expansion

public lemma far : (5:ℂ) ∉ body c := by
  intro a
  have b : ‖(5:ℂ)‖ ≤ 2 := a 0
  norm_num at b

public lemma Follow.pad (k : Follow c x y n) (p : y ∉ body c) (l : n ≤ m) :
    Follow c x y m := by
  intro i z t
  obtain ⟨q,j,a⟩ := k i z t
  exact ⟨_,j,a.pad (fun v ↦ p (j ▸ (show (quad c)^[i] q ∈ body c from forward v i))) l⟩

public theorem finite_targets (h : c ∈ M) (v : S.Finite) (b : S ⊆ (body c)ᶜ) :
    ∃ m : ℕ, ∀ y ∈ S, Follow c y 5 m := by
  induction S, v using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ v ↦ v.elim⟩
  | @insert a S _ _ ih =>
    obtain ⟨m,l⟩ := ih (fun _ k ↦ b (.inr k))
    obtain ⟨n,g⟩ := follow h (b (.inl rfl)) far
    refine ⟨max m n,?_⟩
    rintro y (rfl|t)
    · exact g.pad far (le_max_right _ _)
    exact (l _ t).pad far (le_max_left _ _)

public theorem uniform_step (h : c ∈ M) :
    ∃ m : ℕ, ∀ z, quad c z = 5 → Follow c z 5 m := by
  let S := {z | quad c z = 5}
  obtain ⟨y,v⟩ := IsAlgClosed.exists_pow_nat_eq (5-c) (by decide : 0 < 2)
  have f : S.Finite := by
    refine (show ({y,-y} : Set ℂ).Finite by simp).subset ?_
    intro x a
    change x^2 + c = 5 at a
    exact eq_or_eq_neg_of_sq_eq_sq x y ((eq_sub_of_add_eq a).trans v.symm)
  exact finite_targets h f fun z j b ↦ far ((show quad c z = 5 from j) ▸
    (show quad c z ∈ body c from forward b 1))

public theorem linear_of (h : c ∈ M) (b : ∀ z, quad c z = 5 → Follow c z 5 L) :
    ∀ S : Set ℂ, S.Finite → S ⊆ (body c)ᶜ →
      ∃ m : ℕ, ∀ n, ∀ z, (quad c)^[n] z ∈ S → Chain c (m+n*L) z 5 := by
  have a (n : ℕ) (z) (e : (quad c)^[n] z = 5) : Chain c (n*L) z 5 := by
    induction n generalizing z with
    | zero =>
      have y : z = 5 := e
      rw [y]
      exact Chain.wait far _
    | succ n ih =>
      rw [iterate_succ_apply'] at e
      obtain ⟨q,d,p⟩ := b _ e n z rfl
      rw [Nat.succ_mul,add_comm]
      exact p.add (ih _ d)
  intro S v t
  obtain ⟨m,g⟩ := finite_targets h v t
  refine ⟨m,fun n z w ↦ ?_⟩
  obtain ⟨y,i,j⟩ := g _ w n z rfl
  exact j.add (a _ _ i)

public theorem linear (h : c ∈ M) :
    ∃ L : ℕ, ∀ S : Set ℂ, S.Finite → S ⊆ (body c)ᶜ →
      ∃ m : ℕ, ∀ n, ∀ z, (quad c)^[n] z ∈ S → Chain c (m+n*L) z 5 := by
  obtain ⟨L,b⟩ := uniform_step h
  exact ⟨L,linear_of h b⟩

end
end MandelbrotArea.Periods.Renorm.Separation
