module

public import MandelbrotArea.LossMass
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
import Ray.Koebe.Koebe
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Hölder's inequality for the losses across one annulus
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

variable {X : ℕ → ℂ} {F : ℕ → ℝ}

variable {α β C κ : ℝ}

public lemma power_cost (s : InfiniteReturns c) (p : 0 < R) (u : 0 < τ)
    (h : Intervals c R τ X n r I F)
    (t : ∑ i ∈ I, (F i-‖critical i c‖) = 128*R-r) (a : r < 65*R)
    (e : α.HolderConjugate β) (v : 2 < β) (l : 0 < C)
    (z : ∑ i ∈ I, charge c τ (F i) i ^ α ≤ C) :
    (τ/4194304 / C ^ (1/α)) ^ β < ∑ i ∈ I, ‖(dyn c (i+1))⁻¹‖ ^ β := by
  have pa : 0 < α := zero_lt_one.trans (Real.holderConjugate_iff.mp e).1
  have pb : 0 < β := by linarith
  have g := Real.inner_le_Lp_mul_Lq_of_nonneg I
    (f:=fun i ↦ charge c τ (F i) i) (g:=fun i ↦ ‖(dyn c (i+1))⁻¹‖)
    e (fun i m ↦ (h.hits i m).2.1.charge_pos u) (fun _ _ ↦ norm_nonneg _)
  have z₀ : 0 ≤ ∑ i ∈ I, charge c τ (F i) i ^ α := Finset.sum_nonneg
    (fun i m ↦ Real.rpow_nonneg ((h.hits i m).2.1.charge_pos u) _)
  have y₀ : 0 ≤ ∑ i ∈ I, ‖(dyn c (i+1))⁻¹‖ ^ β := by positivity
  have d := (mass s p u h t a).trans_le (g.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow z₀ z (by positivity))
      (Real.rpow_nonneg y₀ _)))
  rw [mul_comm (C ^ (1/α))] at d
  have w := Real.rpow_lt_rpow (by positivity) ((div_lt_iff₀ (by positivity)).mpr d) pb
  rwa [one_div β,Real.rpow_inv_rpow y₀ pb.ne'] at w

public lemma Hit.small (h : Hit c R τ X i r) (s : InfiniteReturns c) (u : 0 < τ)
    (d : τ*R*‖dyn c i‖ < 1048576) :
    τ/268435456 < ‖(dyn c (i+1))⁻¹‖ := by
  have b := norm_pos_iff.mpr (s.nonzero (i+1))
  rw [norm_inv,← one_div,lt_div_iff₀ b,dyn_succ,norm_mul,norm_mul,
    show ‖(2:ℂ)‖=2 by norm_num]
  linarith only [d,mul_le_mul_of_nonneg_right (h.lt.le.trans h.2.1)
    (mul_nonneg u.le (norm_nonneg (dyn c i)))]

/-- A crossing forces a fixed amount of inverse derivative mass in a ratio-two annulus.
    The exponent is strictly larger than two. -/
public theorem crossing_power :
    ∃ β : ℝ, 2 < β ∧ ∀ τ : ℝ, 0 < τ → ∃ κ : ℝ, 0 < κ ∧
      ∀ {c R X n r}, InfiniteReturns c → 0 < R → Trail c R τ X n r → r < 64*R →
        ∃ ρ, 0 < ρ ∧ ρ ≤ 128*R ∧ ∃ I : Finset ℕ,
          (∀ i ∈ I, i < n ∧ (∃ b, Hit c R τ X i b) ∧
            ρ/2 < ‖critical i c‖ ∧ ‖critical i c‖ ≤ ρ) ∧
          κ < ∑ i ∈ I, ‖(dyn c (i+1))⁻¹‖ ^ β := by
  obtain ⟨α,C,pa,qa,l,w⟩ := packed_loss
  let β := α/(α-1)
  have v : 2 < β := (lt_div_iff₀ (by linarith : 0 < α-1)).mpr (by linarith)
  have e : α.HolderConjugate β := (Real.holderConjugate_iff_eq_conjExponent pa).mpr rfl
  refine ⟨β,v,fun τ u ↦ ⟨min ((τ/4194304 / C ^ (1/α)) ^ β) ((τ/268435456) ^ β),
    by positivity,?_⟩⟩
  intro c R X n r s p h a
  by_cases d : ∀ i < n, ∀ b, Hit c R τ X i b → 1048576 ≤ τ*R*‖dyn c i‖
  · obtain ⟨j,m,b,t,k,f⟩ := h.prefix s p u (by linarith) d
    obtain ⟨I,F,g,y⟩ := t.total
    have z := w (I:=I) (X:=X) (F:=F) s p u fun i o ↦
      ⟨(g.hits i o).2.1,d _ ((g.hits i o).1.trans_le m) _ (g.hits i o).2.1⟩
    refine ⟨128*R,by positivity,le_rfl,I,fun i o ↦ ?_,
      lt_of_le_of_lt (min_le_left _ _) (power_cost s p u g y f e v l z)⟩
    obtain ⟨r₀,M,B⟩ := g.hits i o
    exact ⟨r₀.trans_le m,⟨_,M⟩,by linarith,M.lt.le.trans M.2.1⟩
  push Not at d
  obtain ⟨i,o,b,g,y⟩ := d
  have q := norm_pos_iff.mpr (s.no_center i)
  refine ⟨_,q,g.lt.le.trans g.2.1,{i},?_,?_⟩
  · intro j z
    obtain rfl := Finset.mem_singleton.mp z
    exact ⟨o,⟨_,g⟩,half_lt_self q,le_rfl⟩
  rw [Finset.sum_singleton]
  exact lt_of_le_of_lt (min_le_right _ _) (Real.rpow_lt_rpow
    (by positivity) (g.small s u y) (by linarith))

end
end MandelbrotArea.Periods.Renorm.Contraction
