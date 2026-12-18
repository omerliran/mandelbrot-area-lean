module

public import MandelbrotArea.LauricellaRadius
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
public import Mathlib.Analysis.Complex.IsIntegral

/-!
# Finite special values of primitives on a neighborhood
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Metric

public theorem I_mem : Complex.I ∈ K :=
  mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)

public theorem rat_mem (q : ℚ) : (q:ℂ) ∈ K := by
  simp

public theorem alg_near (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ ball x r, y ∈ K := by
  let F := fun t : ℝ × ℝ ↦ (t.1:ℂ) + t.2 * Complex.I
  have g : Surjective F := fun z ↦ ⟨(z.re,z.im),Complex.re_add_im z⟩
  have h : Continuous F := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have q : DenseRange (fun x : ℚ ↦ (x:ℝ)) := Rat.denseRange_cast
  obtain ⟨⟨u,v⟩,e⟩ := (g.denseRange.comp (q.prodMap q) h).exists_mem_open
    isOpen_ball (nonempty_ball.mpr hr)
  refine ⟨_,e,?_⟩
  simp only [comp_apply,Prod.map,F,Complex.ofReal_ratCast]
  exact K.add_mem (rat_mem u) (K.mul_mem (rat_mem v) I_mem)

@[expose] public def LocalForm (f : ℂ → ℂ) (x : ℂ) :=
  ∃ (s : Set ℂ) (G : ℂ → ℂ), IsOpen s ∧ x ∈ s ∧
    (∀ t ∈ s, HasDerivAt G (f t) t) ∧ (∀ t ∈ s, t ∈ K → G t ∈ constants)

public lemma local_of_series {J : Type} [Fintype J] {A : J → ℂ} {h : J → ℕ} {r : ℝ}
    (u : x ∈ ball y r) (hy : y ∈ K) (hf : f y ∈ K)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : ∀ j, A j ∈ K) (hc : ∀ i, c i ∈ K) (e : Small b (scale a c r))
    (p : ∀ z ∈ ball (0:ℂ) r,
      f (y+z) = f y + ∑ j, A j * (z ^ h j * series 1 b (scale a c z))) :
    LocalForm f x := by
  let G := fun z ↦ f y * z + ∑ j, A j * primitive (h j) a b c z
  refine ⟨ball y r,fun t ↦ G (t-y),isOpen_ball,u,?_,?_⟩
  · intro t ht
    have hz : t-y ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by
      rw [← dist_eq_norm];exact ht)
    have m := p (t-y) hz
    rw [add_sub_cancel] at m
    have d : HasDerivAt G (f t) (t-y) := by
      rw [m]
      exact (hasDerivAt_const_mul (f y)).add (HasDerivAt.fun_sum
        fun j _ ↦ (primitive_deriv e hz (h j)).const_mul (A j))
    have g := d.comp t ((hasDerivAt_id' t).sub_const y)
    rw [mul_one] at g
    exact g
  · intro t ht hv
    have hz : ‖t-y‖ ≤ r := by rw [← dist_eq_norm];exact (mem_ball.mp ht).le
    have k := K.sub_mem hv hy
    exact constants.add_mem (constants.mul_mem (of_alg hf) (of_alg k))
      (constants.sum_mem fun j _ ↦ constants.mul_mem (of_alg (hA j))
        (of_primitive _ ha hb hc k (small_mono e hz)))

public theorem Regular.localForm (p : Regular S f) (e : x ∈ S) : LocalForm f x := by
  obtain ⟨H,B,m⟩ := p.normal
  obtain ⟨J,_,h,A,hA,HA⟩ := m.polyH.baseOnly
  obtain ⟨I,_,a,b,C,ha,hb,hc,hr⟩ := m.polynomial_residual.nonlinear.mixed
  obtain ⟨r,rp,rg⟩ := m.radius b ha hc e
  obtain ⟨y,hy,k⟩ := alg_near x rp
  obtain ⟨s,g,t⟩ := rg y hy
  refine local_of_series (A:=fun j ↦ A j y) (h:=h) (mem_ball_comm.mp hy) k
    ((m.scalar y s).2 k) ha hb (fun j ↦ (hA j y s).2 k) (fun i ↦ (hc i y s).2 k) g ?_
  intro z hz
  obtain ⟨q,w,v⟩ := t z hz
  obtain ⟨d,u⟩ := m.nonlinear_eq s q w rfl
  rw [hr,Finset.sum_mul] at u
  simp only [mul_assoc,← pow_succ] at u
  have h := (small_mono g (mem_ball_zero_iff.mp hz).le).value u v 1
  rw [pow_one] at h
  rw [h,← sub_eq_iff_eq_add',d,HA,Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _

end
end MandelbrotArea.Lauricella
