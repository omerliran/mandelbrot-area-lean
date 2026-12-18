module

public import MandelbrotArea.LevelExpansion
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Intersections within a tower

Two different translates share at most one point. Moreover the entire
intersection, if nonempty, is fixed by the return. The proof uses
injectivity only on the tail after the critical step.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public theorem Family.iUnion {ι : Type} [Finite ι] [Nonempty ι] {Y : ι → Set ℂ}
    (s : ∀ i, Family H (Y i)) : Family H (⋃ i, Y i) := by
  classical
  let b := Classical.arbitrary ι
  have a (S : Set ι) (t : S.Finite) : Family H (Y b ∪ ⋃ i ∈ S, Y i) := by
    induction S,t using Set.Finite.induction_on with
    | empty => simpa using s b
    | @insert i S _ _ ih =>
      rw [biUnion_insert,← union_assoc,union_right_comm]
      exact ih.union (s i)
  simpa [union_eq_self_of_subset_left (subset_iUnion Y b)] using a univ (finite_univ)

public lemma tile_add (t : x ∈ tile c q U i) (n : ℕ) :
    (quad c)^[n] x ∈ tile c q U (n+i) := by
  obtain ⟨y,a,rfl⟩ := t
  exact ⟨_,a,iterate_add_apply _ _ _ _⟩

public lemma tile_mod (t : x ∈ tile c q U i) : x ∈ tile c q U (i%q) := by
  obtain ⟨y,a,rfl⟩ := t
  have b := Level.advance.iterate (i/q) a
  rw [← iterate_mul] at b
  exact ⟨_,b,by rw [← iterate_add_apply,Nat.mod_add_div]⟩

public lemma tile_next (i : ℕ) :
    MapsTo ((quad c)^[q]) (tile c q U i) (tile c q U i) := by
  rintro _ ⟨y,a,rfl⟩
  exact ⟨_,Level.advance a,by rw [← iterate_add_apply,← iterate_add_apply,add_comm]⟩

public lemma wrap (t : x ∈ tile c q U i) (l : i ≤ q) :
    (quad c)^[q-i] x ∈ filled ((quad c)^[q]) U := by
  obtain ⟨y,a,rfl⟩ := t
  rw [← iterate_add_apply,Nat.sub_add_cancel l]
  exact Level.advance a

public theorem tile_thin (s : Level c q U V) (a : i < j) (l : j < q) :
    (tile c q U i ∩ tile c q U j).Subsingleton := by
  by_cases b : i = 0
  · subst i
    rw [tile_zero]
    exact s.thin _ a l
  have h (x) (t : x ∈ tile c q U i ∩ tile c q U j) :
      (quad c)^[q-i] x ∈ filled ((quad c)^[q]) U ∩ tile c q U (j-i) := by
    refine ⟨wrap t.1 (by omega),?_⟩
    have v := tile_mod (tile_add t.2 (q-i))
    rwa [show q-i+j=j-i+q by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : j-i < q)] at v
  have e : tile c q U i ⊆ (quad c)^[i] '' U := image_mono fun _ t ↦ t 0
  intro x t y r
  apply tail_inj s.restriction (by omega : 0 < i) (by omega) (e t.1) (e r.1)
  exact s.thin (j-i) (by omega) (by omega) (h _ t) (h _ r)

public theorem thin_pair (s : Level c q U V) (a : i < q) (l : j < q) (e : i ≠ j) :
    (tile c q U i ∩ tile c q U j).Subsingleton := by
  rcases lt_or_gt_of_ne e with t|t
  · exact tile_thin s t l
  rw [inter_comm]
  exact tile_thin s t a

public theorem point_contact (s : Level c q U V) (a : i < q) (l : j < q) (e : i ≠ j)
    (u : x ∈ tile c q U i) (v : x ∈ tile c q U j) : (quad c)^[q] x = x :=
  thin_pair s a l e ⟨tile_next i u,tile_next j v⟩ ⟨u,v⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
