module

public import MandelbrotArea.PackingSaving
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A summable exponent strictly below two
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

variable {F : ℕ → ℂ → ℂ} {P : ℕ → ℂ} {W : ℕ → ℝ}
variable {L : ℕ → Index} {A : Index}
variable {α B : ℝ}

public structure Budget (a α B : ℝ) : Prop where
  rate : Gain a 2 (1/100)
  gt : 1 < α
  lt : α < 2
  pos : 0 < B
  balance : ∀ {R : ℝ}, 0 < R →
    4096 * (2*R)^α + (4095+a^α) * (B*(R/64)^α) ≤ B*R^α

public lemma exponent : ∃ a α B, Budget a α B := by
  obtain ⟨a,h⟩ := gain 2 (by norm_num : (0:ℝ) < 1/100)
  have q : 4095 + a ^ (2:ℝ) < (64:ℝ) ^ (2:ℝ) := by
    have l := Real.rpow_lt_one h.pos.le h.lt (by norm_num : (0:ℝ) < 2)
    rw [Real.rpow_two (64:ℝ)]
    linarith
  have t : ∀ᶠ x : ℝ in 𝓝 2, 4095+a^x < (64:ℝ)^x :=
    (continuousAt_const.add (Real.continuousAt_const_rpow h.pos.ne')).eventually_lt
      (Real.continuousAt_const_rpow (by norm_num)) q
  have F : ∀ᶠ x : ℝ in 𝓝[<] 2, x < 2 ∧ 1 < x ∧ 4095+a^x < (64:ℝ)^x := by
    filter_upwards [Ioo_mem_nhdsLT (show (1:ℝ) < 2 by norm_num),
      t.filter_mono nhdsWithin_le_nhds] with x e j
    exact ⟨e.2,e.1,j⟩
  obtain ⟨α,l,u,p⟩ := F.exists
  let B := 4096 * (2:ℝ)^α * 64^α / (64^α-(4095+a^α))
  have g : 0 < 64^α-(4095+a^α) := sub_pos.mpr p
  have m : B * (64^α-(4095+a^α)) = 4096 * (2:ℝ)^α * 64^α := div_mul_cancel₀ _ g.ne'
  refine ⟨a,α,B,h,u,l,by unfold B; positivity,?_⟩
  intro R r
  rw [Real.div_rpow r.le (by norm_num),Real.mul_rpow (by norm_num) r.le]
  have y := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 64) α
  field_simp
  linarith [congrArg (fun x ↦ x*R^α) m]

public lemma sum_children (L : ℕ → Index) (f : ℕ → ℝ) (A : Index) {W T S : ℝ}
    (all : ∀ j, ∑ i ∈ group I L j, f i ≤ W+T)
    (special : ∑ i ∈ group I L A, f i ≤ W+S) :
    ∑ i ∈ I, f i ≤ 4096*W+4095*T+S := by
  let V := fun j ↦ ∑ i ∈ group I L j, f i
  have a : ∑ j, V j = ∑ i ∈ I, f i :=
    Finset.sum_fiberwise_of_maps_to (g:=L) (fun _ _ ↦ Finset.mem_univ _) _
  have q := (Finset.univ.erase A).sum_le_card_nsmul V (W+T) (fun j _ ↦ all j)
  rw [nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),grid_card] at q
  norm_num at q
  change V A ≤ W+S at special
  rw [← a]
  linarith

end Packing

end
end MandelbrotArea.Univalent
