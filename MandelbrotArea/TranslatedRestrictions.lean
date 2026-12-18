module

public import MandelbrotArea.RepellingSingleton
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
# A translated restriction and its overlap with the central disk

Retaining both the image of the source and the condition on the
remaining iterates gives an open set defining a translated filled set.
The return map is injective on its overlap with the original source.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

@[expose] public def shifted (c : ℂ) (q : ℕ) (U : Set ℂ) (i : ℕ) :=
  ((quad c)^[i] '' U) ∩ ((quad c)^[q-i]) ⁻¹' U

public theorem translated (d : i ≤ q) :
    filled ((quad c)^[q]) (shifted c q U i) = tile c q U i := by
  ext z
  have e (x : ℂ) (n : ℕ) :
      ((quad c)^[q])^[n] ((quad c)^[i] x) = (quad c)^[i] (((quad c)^[q])^[n] x) := by
    rw [← iterate_mul,← iterate_add_apply,add_comm,iterate_add_apply,iterate_mul]
  constructor
  · intro a
    obtain ⟨x,b,l⟩ : z ∈ (quad c)^[i] '' U := (a 0).1
    subst z
    refine ⟨x,?_,rfl⟩
    rintro (_|n)
    · exact b
    have w : (quad c)^[q-i] (((quad c)^[q])^[n] ((quad c)^[i] x)) ∈ U := (a n).2
    rw [e,← iterate_add_apply,Nat.sub_add_cancel d,← iterate_succ_apply' ((quad c)^[q]) n x] at w
    exact w
  rintro ⟨x,b,rfl⟩ n
  rw [e]
  refine ⟨⟨_,b n,rfl⟩,?_⟩
  rw [mem_preimage,← iterate_add_apply,Nat.sub_add_cancel d,← iterate_succ_apply' ((quad c)^[q]) n x]
  exact b _

public lemma first_step (s : QuadraticLike ((quad c)^[q]) U V) (p : 0 < q)
    (u : x ∈ U) (v : y ∈ U) (e : (quad c)^[q] x = (quad c)^[q] y) : quad c x = quad c y := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,h⟩ := s.charts
  exact h.tail_injective (mem_image_of_mem _ u) (mem_image_of_mem _ v) e

public lemma equal_after (p : 0 < i) (e : quad c x = quad c y) :
    (quad c)^[i] x = (quad c)^[i] y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [iterate_succ_apply,iterate_succ_apply,e]

public lemma tail_inj (s : QuadraticLike ((quad c)^[q]) U V) (p : 0 < i) (l : i ≤ q) :
    InjOn ((quad c)^[q-i]) ((quad c)^[i] '' U) := by
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ e
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel l] at e
  exact equal_after p (first_step s (p.trans_le l) a b e)

public theorem injective (s : QuadraticLike ((quad c)^[q]) U V) (p : 0 < i) (l : i < q) :
    InjOn ((quad c)^[q]) (U ∩ shifted c q U i) := by
  intro x u y v e
  exact tail_inj s p l.le u.2.1 v.2.1 (equal_after (Nat.sub_pos_of_lt l)
    (first_step s (p.trans l) u.1 v.1 e))

public lemma shifted_open (c : ℂ) (q i : ℕ) (o : IsOpen U) :
    IsOpen (shifted c q U i) :=
  (iterate_open c i U o).inter (o.preimage (entire _ _).continuous)

public lemma filled_inter : filled f (U ∩ V) = filled f U ∩ filled f V := by
  ext z
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1,fun i ↦ (h i).2⟩,fun h i ↦ ⟨h.1 i,h.2 i⟩⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
