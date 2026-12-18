module

public import MandelbrotArea.LandingRate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Return periods and radii of the little filled Julia sets
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

public theorem level_power (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ {q U V R}, Level c q U V →
      (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) → C ≤ (q:ℝ)^3 * R^p := by
  obtain ⟨K,e,t⟩ := Carve.level_return
  obtain ⟨D,w,h⟩ := power s d K p
  refine ⟨D / (8 * 2048^p * K),by positivity,?_⟩
  intro q U V R a b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
  obtain ⟨r,v,⟨⟨y,g,rfl⟩,_⟩,i,l,z,_,k⟩ := t s a
  have m := h _ (Nat.succ_pos i) k.le
  rw [size,zero_start] at m
  have o : (↑(i+1:ℕ):ℝ)+1 ≤ 2*↑(n+1:ℕ) := by
    push_cast
    linarith [show (i:ℝ) ≤ n by exact_mod_cast l]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 8 * 2048^p * K)).mpr
  have j : 0 < R := v.trans_le (b _ g)
  calc
    D ≤ _ := m
    _ ≤ (2*↑(n+1:ℕ))^3 * (2048*R)^p * K := by
      have r : ‖critical i c‖ ≤ 2048*R := by linarith [b _ g]
      gcongr
    _ = _ := by rw [mul_pow (2048:ℝ)]; ring

public theorem level_rate (s : InfiniteReturns c) (d : ¬ ∃ B, 0 < B ∧ Supply c B)
    (B : ℝ) (p : ℕ) : ∀ᶠ q : ℕ in atTop, ∀ {U V R}, Level c q U V →
      (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) → B < (q:ℝ)*R^p := by
  obtain ⟨C,w,t⟩ := level_power s d (p*4)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (B^4/C))] with q l U V R a b
  have v : B^4 < q*C := (div_lt_iff₀ w).mp l
  have o : 0 ≤ R := (norm_nonneg _).trans (b 0 a.critical)
  by_contra! e
  apply (pow_le_pow_left₀ (by positivity) e 4).not_gt
  exact v.trans_le (by
    have z := mul_le_mul_of_nonneg_left (t a b) (Nat.cast_nonneg (α := ℝ) q)
    rw [pow_mul] at z
    convert z using 1
    ring)

public theorem of_levels (s : InfiniteReturns c) (B : ℝ) (p : ℕ)
    (h : ∃ᶠ q : ℕ in atTop, ∃ U V R, Level c q U V ∧
      (∀ x ∈ filled ((quad c)^[q]) U, ‖x‖ ≤ R) ∧ (q:ℝ)*R^p ≤ B) :
    ∃ A, 0 < A ∧ Supply c A := by
  by_contra d
  obtain ⟨q,⟨_,_,_,a,b,t⟩,m⟩ := (h.and_eventually (level_rate s d B p)).exists
  exact (m a b).not_ge t

end Landing

end
end MandelbrotArea.Periods.Ramified
