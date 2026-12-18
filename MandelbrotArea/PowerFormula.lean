module

public import MandelbrotArea.PowerRemoval
public import MandelbrotArea.TraceAssembly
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The partial fraction formula for inverse multiplier powers

For a fixed iterate m and exponent k, keep exactly the principal parts
of the trace of order mk at centers of periods dividing m. There is no
polynomial remainder because both sides vanish at infinity.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


public lemma power_cancellation (p : 0 < m) (d : 0 < k) (e : m*k = n+1) (a : ℂ) :
    ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] a, ‖powerTrace m k z - polarSum n (centerSet m) z‖ ≤ B := by
  by_cases v : a ∈ centerSet m
  · let S := candidates (n+1) \ centerSet m
    have t : centerSet m ⊆ candidates (n+1) :=
      centerSet_sub p (e ▸ Nat.le_mul_of_pos_right m d)
    obtain ⟨B,h⟩ := polarSum_bound (show a ∉ S from fun i ↦ (Finset.mem_sdiff.mp i).2 v) n
    refine ⟨2^(m*k)+B,?_⟩
    have l := (isOpen_test m).eventually_mem (centerSet_test p v)
    filter_upwards [eventually_off (forbidden_finite (Nat.succ_pos n)) a,
      (l.and h).filter_mono nhdsWithin_le_nhds] with z b y
    have u := repeat_bound p d y.1
    have g : powerTrace (m*k) 1 z - polarSum n (centerSet m) z = polarSum n S z := by
      rw [e,regular_trace b,(plain_parts n).polar_sum (fun x ↦ b (.inr x)),
        polarSum,polarSum,Finset.sum_sdiff_eq_sub t]
    calc
      _ = ‖(powerTrace m k z - powerTrace (m*k) 1 z) + polarSum n S z‖ := by
        rw [← g,sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (by rw [norm_sub_rev]; exact u) y.2)
  obtain ⟨B,h⟩ := power_local p v k
  obtain ⟨C,l⟩ := polarSum_bound v n
  exact ⟨B+C,((h.and l).filter_mono nhdsWithin_le_nhds).mono fun _ i ↦
    (norm_sub_le _ _).trans (add_le_add i.1 i.2)⟩

public theorem power_parts (p : 0 < m) (d : 0 < k) (e : m*k = n+1)
    (v : c ∉ forbidden m) :
    powerTrace m k c = polarSum n (centerSet m) c := by
  apply sub_eq_zero.mp
  have y := centerSet_sub (n:=m) p le_rfl
  refine bounded_liouville (f:=fun z ↦ powerTrace m k z - polarSum n (centerSet m) z)
    (forbidden_finite p) ?_ (power_cancellation p d e) ?_ v
  · exact fun _ a ↦ (power_analytic p a _).fun_sub
      (polarSum_analytic (fun h ↦ a (.inr (y h))) _)
  · simpa using (power_decay p d).sub (polarSum_zero n (centerSet m))

public lemma centerSet_image (m : ℕ) :
    (roots (m-1)).image Subtype.val = centerSet m := image_roots _

public lemma root_div {a : ↑centers} (p : 0 < m) :
    a ∈ roots (m-1) ↔ duration a ∣ m := by
  rw [root_iff,Nat.sub_add_cancel p]

public theorem power_formula (p : 0 < m) (d : 0 < k) (e : m*k = n+1)
    (v : c ∉ forbidden m) :
    powerTrace m k c = ∑ a ∈ roots (m-1), kernel n a (fun z ↦ (c-z)⁻¹) := by
  rw [power_parts p d e v,polarSum,← centerSet_image m,Finset.sum_image Subtype.val_injective.injOn]
  apply Finset.sum_congr rfl
  intro a h
  have t : a ∈ roots n :=
    root_iff.mpr (e ▸ dvd_mul_of_dvd_left ((root_div p).mp h) k)
  have b : c ≠ a.val := by
    intro l
    have j := root_candidate h
    rw [Nat.sub_add_cancel p] at j
    exact v (.inr (l.symm ▸ j))
  rw [polar_coeff (numerator_analytic _ _) (sub_ne_zero.mpr b)]
  have g := tested_root _ t (show AnalyticAt ℂ (fun z ↦ (c-z)⁻¹) a.val from
    (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr b))
  simp only [tested,sub_add_eq_sub_sub] at g
  exact g

end
end MandelbrotArea.Periods.Susceptibility
