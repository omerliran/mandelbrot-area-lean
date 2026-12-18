module

public import MandelbrotArea.LauricellaFiber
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
# Dividing out the vertical displacement
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

public lemma Poly.tendsto {α : Type} {l : Filter α} {u z v : α → ℂ} {s t : ℂ}
    (p : Poly S P) (e : x ∈ S) (hu : Tendsto u l (𝓝 x)) (hz : Tendsto z l (𝓝 s))
    (hv : Tendsto v l (𝓝 t)) :
    Tendsto (fun i ↦ P (u i) (z i) (v i)) l (𝓝 (P x s t)) := by
  obtain ⟨I,_,a,b,C,g,r⟩ := p
  simp_rw [r]
  exact tendsto_finsetSum _ fun j _ ↦
    ((((g j x e).1.tendsto.comp hu).mul (hz.pow _)).mul (hv.pow _))

public lemma Poly.scalar_zero (p : Poly S P) : Scalar S (fun x ↦ P x 0 0) := by
  intro x e
  refine ⟨p.tendsto e tendsto_id tendsto_const_nhds tendsto_const_nhds,?_⟩
  intro h
  obtain ⟨I,_,a,b,C,g,r⟩ := p
  simp only [r]
  exact K.sum_mem fun i _ ↦ K.mul_mem
    (K.mul_mem ((g i x e).2 h) (K.pow_mem K.zero_mem (a i))) (K.pow_mem K.zero_mem (b i))

public lemma Poly.divide (p : Poly S P) :
    ∃ B, Poly S B ∧ ∀ x z v, P x z v = P x z 0 + v * B x z v := by
  obtain ⟨I,_,a,b,C,g,r⟩ := p
  let D := fun i ↦ if b i = 0 then fun _ : ℂ ↦ (0:ℂ) else C i
  refine ⟨fun x z v ↦ ∑ i, D i x * z^a i * v^(b i-1),
    ⟨I,inferInstance,a,fun i ↦ b i-1,D,?_,fun _ _ _ ↦ rfl⟩,?_⟩
  · intro i
    unfold D
    split
    · exact scalar_const _ K.zero_mem
    · exact g i
  intro x z v
  simp only [r,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold D
  cases b i with
  | zero => simp
  | succ n => simp [pow_succ]; ring

public lemma Poly.slope {B : ℂ → ℂ → ℂ → ℂ} (p : Poly S B) (e : x ∈ S)
    (r : ∀ v, P x 0 v = P x 0 0 + v * B x 0 v) :
    HasDerivAt (fun v ↦ P x 0 v) (B x 0 0) (0:ℂ) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (p.tendsto e tendsto_const_nhds tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (α:=ℂ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have h : v ≠ 0 := hv
  simp only [zero_add,smul_eq_mul,id]
  rw [r v,add_sub_cancel_left,inv_mul_cancel_left₀ h]

public lemma Poly.baseOnly (p : Poly S P) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℕ) (C : ι → ℂ → ℂ),
      (∀ i, Scalar S (C i)) ∧ ∀ x z, P x z 0 = ∑ i, C i x * z^a i := by
  obtain ⟨I,_,a,b,C,g,r⟩ := p
  refine ⟨I,inferInstance,a,fun i x ↦ C i x * (0:ℂ)^b i,
    fun i ↦ (g i).mul (scalar_const _ (K.pow_mem K.zero_mem (b i))),?_⟩
  intro x z
  rw [r]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

public lemma Poly.removeConstant (p : Poly S P) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (C : ι → ℂ → ℂ),
      (∀ i, 0 < a i) ∧ (∀ i, Scalar S (C i)) ∧
        ∀ x z v, P x z v - P x 0 v = ∑ i, scale a (fun i ↦ C i x) z i * v^b i := by
  obtain ⟨I,_,a,b,C,g,r⟩ := p
  let D := fun i ↦ if a i = 0 then fun _ : ℂ ↦ (0:ℂ) else C i
  refine ⟨I,inferInstance,fun i ↦ max 1 (a i),b,D,fun i ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_,?_⟩
  · intro i
    unfold D
    split
    · exact scalar_const _ K.zero_mem
    · exact g i
  intro x z v
  rw [r,r,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scale,D]
  cases a i with
  | zero => simp
  | succ n => simp

/-- Deleting monomials on both coordinate axes. -/
public lemma Poly.mixed (p : Poly S P) :
    ∃ (ι : Type) (_ : Fintype ι) (a b : ι → ℕ) (C : ι → ℂ → ℂ),
      (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ (∀ i, Scalar S (C i)) ∧
        ∀ x z v, P x z v - P x 0 v - (P x z 0 - P x 0 0) =
          ∑ i, scale a (fun i ↦ C i x) z i * v^b i := by
  obtain ⟨I,_,a,b,C,ha,g,r⟩ := p.removeConstant
  let D := fun i ↦ if b i = 0 then fun _ : ℂ ↦ (0:ℂ) else C i
  refine ⟨I,inferInstance,a,fun i ↦ max 1 (b i),D,ha,
    fun i ↦ lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),?_,?_⟩
  · intro i
    unfold D
    split
    · exact scalar_const _ K.zero_mem
    · exact g i
  intro x z v
  rw [r,r,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [scale,D]
  cases b i <;> simp

end
end MandelbrotArea.Lauricella
