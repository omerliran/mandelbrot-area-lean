module

public import MandelbrotArea.LauricellaRegular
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
# A convergence radius uniform in the expansion center
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Metric

public lemma Normal.good (p : Normal S f H B) (e : x ∈ S) :
    ∀ᶠ t : ℂ × ℂ in 𝓝 (x,0), t.1 ∈ S ∧ t.1 + t.2 ∈ S ∧ den f B t.1 t.2 ≠ 0 ∧
      ‖(den f B t.1 t.2)⁻¹‖ ≤ 2 := by
  have h := (p.scalar x e).1.tendsto
  have a : Tendsto Prod.fst (𝓝 (x,(0:ℂ))) (𝓝 x) := continuous_fst.continuousAt
  have b : Tendsto Prod.snd (𝓝 (x,(0:ℂ))) (𝓝 (0:ℂ)) := continuous_snd.continuousAt
  have m := a.add b
  rw [add_zero] at m
  have t : Tendsto (fun t : ℂ × ℂ ↦ den f B t.1 t.2) (𝓝 (x,0)) (𝓝 1) := by
    have d := p.polyB.tendsto e a b ((h.comp m).sub (h.comp a))
    rw [sub_self,p.unit x e] at d
    exact d
  have y := (t.inv₀ one_ne_zero).norm
  rw [inv_one,norm_one] at y
  filter_upwards [a (p.isOpen.mem_nhds e),m (p.isOpen.mem_nhds e),t.eventually_ne one_ne_zero,
    y.eventually (gt_mem_nhds one_lt_two)] with t ha hm hd hv
  exact ⟨ha,hm,hd,le_of_lt hv⟩

public lemma small_near (b : ι → ℕ) (ha : ∀ i, 0 < a i) (hc : ∀ i, Scalar S (C i))
    (e : x ∈ S) :
    ∀ᶠ t : ℂ × ℂ in 𝓝 (x,0), Small b (scale a (fun i ↦ C i t.1) t.2) := by
  have u : Tendsto Prod.fst (𝓝 (x,(0:ℂ))) (𝓝 x) := continuous_fst.continuousAt
  have v : Tendsto Prod.snd (𝓝 (x,(0:ℂ))) (𝓝 (0:ℂ)) := continuous_snd.continuousAt
  have t : Tendsto (fun t : ℂ × ℂ ↦ size b (scale a (fun i ↦ C i t.1) t.2))
      (𝓝 (x,0)) (𝓝 0) := by
    have g := tendsto_finsetSum (f:=fun i (t : ℂ × ℂ) ↦
      2^(1+b i)*‖C i t.1*t.2^a i‖) Finset.univ (fun i _ ↦
        (((hc i x e).1.tendsto.comp u).mul (v.pow (a i))).norm.const_mul (2^(1+b i)))
    simpa only [size,scale,zero_pow (ha _).ne',mul_zero,norm_zero,Finset.sum_const_zero] using g
  exact t.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

public theorem Normal.radius (p : Normal S f H B) (b : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, Scalar S (C i)) (e : x ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball x r, y ∈ S ∧ Small b (scale a (fun i ↦ C i y) r) ∧
      ∀ z ∈ ball (0:ℂ) r, y + z ∈ S ∧ den f B y z ≠ 0 ∧ ‖(den f B y z)⁻¹‖ ≤ 2 := by
  obtain ⟨R,hR,g⟩ := Metric.eventually_nhds_iff.mp ((p.good e).and (small_near b ha hc e))
  let r := R/2
  have hr : 0 < r := half_pos hR
  have ht : r < R := half_lt_self hR
  refine ⟨r,hr,?_⟩
  intro y hy
  have h : dist y x < R := (mem_ball.mp hy).trans ht
  have u := g (y:=(y,(r:ℂ))) (by
    rw [Prod.dist_eq]
    exact max_lt h (by simpa [Complex.norm_real,Real.norm_of_nonneg hr.le] using ht))
  refine ⟨u.1.1,u.2,fun z hz ↦ ?_⟩
  exact (g (y:=(y,z)) (by rw [Prod.dist_eq]; exact max_lt h ((mem_ball.mp hz).trans ht))).1.2

end
end MandelbrotArea.Lauricella
