module

public import MandelbrotArea.LauricellaPochhammer
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite expression syntax with checked convergence at algebraic arguments
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

public lemma sd_reindex {J : Type} [Fintype J] (e : J ≃ ι)
    (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) :
    sdValue h (a ∘ e) (b ∘ e) (c ∘ e) = sdValue h a b c := by
  unfold sdValue
  rw [← (e.arrowCongr (Equiv.refl ℕ)).tsum_eq (sdTerm h a b c)]
  apply tsum_congr
  intro d
  let D := (e.arrowCongr (Equiv.refl ℕ)) d
  have hd (i : J) : D (e i) = d i := by simp [D]
  have q (f : ι → ℕ) : dot (f ∘ e) d = dot f D :=
    Fintype.sum_equiv e _ _ (fun i ↦ by simp [hd])
  have t : count d = count D := Fintype.sum_equiv e _ _ (fun i ↦ (hd i).symm)
  have r : denom d = denom D := Fintype.prod_equiv e _ _ (fun i ↦ by simp [hd])
  have m : mon (c ∘ e) d = mon c D := Fintype.prod_equiv e _ _ (fun i ↦ by simp [hd])
  simp only [sdTerm,total,q,t,r,m]
  rfl

public structure Data where
  n : ℕ
  h : ℕ
  a : Fin n → ℕ
  b : Fin n → ℕ
  c : Fin n → K
  top : ∀ i, 0 < a i
  bottom : ∀ i, 0 < b i
  small : Small b (fun i ↦ (c i).val)

@[expose] public def Data.atPoint (D : Data) := sdValue D.h D.a D.b (fun i ↦ (D.c i).val)

public theorem Data.absolute (D : Data) :
    Summable (fun d ↦ ‖sdTerm D.h D.a D.b (fun i ↦ (D.c i).val) d‖) :=
  D.small.sd_absolute _ _

public theorem from_data (h : ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (p : ∀ i, c i ∈ K) (u : Small b c) :
    ∃ D : Data, D.atPoint = sdValue h a b c := by
  let e := (Fintype.equivFin ι).symm
  have y : size (b ∘ e) (c ∘ e) = size b c := Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  exact ⟨⟨_,h,a ∘ e,b ∘ e,fun i ↦ ⟨c (e i),p _⟩,fun i ↦ ha _,fun i ↦ hb _,
    y.le.trans u⟩,sd_reindex e h a b c⟩

public inductive Formula where
  | alg : K → Formula
  | hyper : Data → Formula
  | add : Formula → Formula → Formula
  | neg : Formula → Formula
  | mul : Formula → Formula → Formula

@[expose] public def Formula.eval : Formula → ℂ
  | .alg z => z
  | .hyper D => D.atPoint
  | .add p q => p.eval + q.eval
  | .neg p => -p.eval
  | .mul p q => p.eval * q.eval

public theorem finite_formula (p : z ∈ constants) : ∃ E : Formula, E.eval = z := by
  induction p using Subring.closure_induction with
  | mem x h =>
    rcases h with u | ⟨I,_,h,a,b,c,ha,hb,hc,g,rfl⟩
    · exact ⟨.alg ⟨x,u⟩,rfl⟩
    obtain ⟨D,t⟩ := from_data h ha hb hc g
    have v : ((h+1:ℂ)⁻¹) ∈ K := K.inv_mem (K.add_mem (K.natCast_mem _) K.one_mem)
    exact ⟨.mul (.alg ⟨_,v⟩) (.hyper D),by rw [Formula.eval,Formula.eval,Formula.eval,t,integral_eq]⟩
  | zero => exact ⟨.alg 0,rfl⟩
  | one => exact ⟨.alg 1,rfl⟩
  | neg _ _ t =>
    obtain ⟨E,rfl⟩ := t
    exact ⟨.neg E,rfl⟩
  | add _ _ _ _ s t =>
    obtain ⟨E,rfl⟩ := s
    obtain ⟨F,rfl⟩ := t
    exact ⟨.add E F,rfl⟩
  | mul _ _ _ _ s t =>
    obtain ⟨E,rfl⟩ := s
    obtain ⟨F,rfl⟩ := t
    exact ⟨.mul E F,rfl⟩

end
end MandelbrotArea.Lauricella
