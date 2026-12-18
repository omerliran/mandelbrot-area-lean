module

public import MandelbrotArea.RimReturnDiameter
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
# Angular constraints on returns with a bounded normalized derivative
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

/-- Avoidance of a slightly enlarged disk on the diameter from 0 to
the endpoint is already enough, even if previous radii have no gap. -/
public theorem Missing.diameter_factor (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < B) (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m x w}, 0 < ‖w‖ → ‖w‖ < δ →
      (quad c)^[m] x = w+w →
      (∀ j < m, ‖w‖ ≤ ‖(quad c)^[j] x‖) →
      (∀ j < m, B*‖w‖ ≤ dist ((quad c)^[j] x) w) →
      dist x c ≤ (C*‖w‖)^2 → K ≤ ‖w‖ * ‖mulAt c x m‖ := by
  obtain ⟨A,l,z⟩ := exists_between (lt_min t one_lt_two)
  obtain ⟨u,d⟩ := lt_min_iff.mp z
  obtain ⟨α,v,p,q,h,H⟩ := Shape.diameter l d.le
  obtain ⟨δ,r,j⟩ := a.shape_factor s p q h (sub_pos.mpr u) (2*C) k
  refine ⟨δ,r,?_⟩
  intro m x w o e y b t₀ z₀
  obtain ⟨F,f,L,M,Y,Z,N⟩ := H (c:=c) (w:=w) o rfl
  apply le_trans _ (mul_le_mul_of_nonneg_right (half_le_self o.le) (norm_nonneg _))
  apply j (half_pos o) ((half_lt_self o).trans e) L M Y le_rfl (y.trans Z.symm)
    (fun n t ↦ by linarith only [b n t]) _ (by rw [show 2*C*(‖w‖/2) = C*‖w‖ by ring];exact z₀)
  · rw [Z,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [o]
  intro i t z k₀
  have G := mem_ball.mp (N k₀)
  linarith only [G,mul_lt_mul_of_pos_right u o,t₀ _ t,dist_triangle ((quad c)^[i] x) (F z) w]

/-- On a first entrance with bounded normalized derivative, an earlier
point approaches the terminal point in complex distance, relative to
its distance from zero. -/
public theorem Missing.near_record (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m x y}, 0 < ‖y‖ → ‖y‖ < δ →
      (quad c)^[m] x = y →
      (∀ j < m, ‖y‖ ≤ 2*‖(quad c)^[j] x‖ ∧
        ‖y‖^2 ≤ ‖(quad c)^[j] x‖^2 + (ε*‖y‖)^2/4) →
      dist x c ≤ (C*‖y‖)^2 → ‖y‖ * ‖mulAt c x m‖ ≤ K →
      ∃ j < m, dist ((quad c)^[j] x) y < ε*‖y‖ := by
  let B := 1 + min (1/2) (ε^2/4)
  have V : 1 < B := lt_add_of_pos_right _ (by positivity)
  have U : B^2 ≤ 1 + ε^2 := by
    have q : B ≤ 1+1/2 := add_le_add_right (min_le_left _ _) _
    have r : B ≤ 1+ε^2/4 := add_le_add_right (min_le_right _ _) _
    nlinarith only [q,r,V,mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr V.le)]
  obtain ⟨δ,d,h⟩ := a.diameter_factor s V (2*C) k
  refine ⟨δ,d,?_⟩
  intro m x y p t w z q f
  let l := y / 2
  have L : l + l = y := by unfold l;ring
  have W : ‖y‖ = 2*‖l‖ := by
    rw [← L,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have F : 0 < ‖l‖ := by linarith only [W,p]
  by_contra! b
  have M := h F (by linarith only [W,p,t]) (w.trans L.symm)
    (fun n i ↦ by linarith only [W,(z n i).1])
  have J : K ≤ ‖l‖ * ‖mulAt c x m‖ := by
    apply M _ (by rw [show 2*C*‖l‖ = C*‖y‖ by rw [W];ring];exact q)
    intro j m₀
    let a₀ := (quad c)^[j] x
    have P : ‖a₀‖^2 + ‖a₀-y‖^2 = 2*(‖a₀-l‖^2 + ‖l‖^2) := by
      have v := parallelogram_law_with_norm ℝ (a₀-l) l
      rw [sub_add_cancel,sub_sub, L] at v
      exact v
    have X := b j m₀
    rw [dist_eq_norm] at X
    rw [dist_eq_norm]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have S := pow_le_pow_left₀ (by positivity) X 2
    have T := (z j m₀).2
    rw [W] at S T
    change (B*‖l‖)^2 ≤ ‖a₀-l‖^2
    linarith only [P,S,T,sq_nonneg (ε*‖l‖),mul_le_mul_of_nonneg_right U (sq_nonneg ‖l‖)]
  rw [W] at f
  linarith only [f,J,k]

public theorem Missing.angular (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (C : ℝ) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {m x y}, 0 < ‖y‖ → ‖y‖ < δ →
      (quad c)^[m] x = y →
      (∀ j < m, ‖y‖ ≤ ‖(quad c)^[j] x‖) →
      dist x c ≤ (C*‖y‖)^2 → ‖y‖ * ‖mulAt c x m‖ ≤ K →
      ∃ j < m, dist ((quad c)^[j] x) y < ε*‖y‖ := by
  obtain ⟨δ,d,h⟩ := a.near_record s e C k
  refine ⟨δ,d,?_⟩
  intro m x y p t w z
  apply h p t w
  exact fun j q ↦ ⟨by linarith only [z j q,p],(pow_le_pow_left₀ p.le (z j q) 2).trans
    (le_add_of_nonneg_right (by positivity))⟩

/-- A bounded derivative after a radial record forces a much stronger
recurrence than comparable moduli alone. -/
public theorem Missing.record_near (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (k : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n}, ‖critical n c‖ < δ →
      (∀ j < n, ‖critical n c‖ ≤ ‖critical j c‖) → ‖dyn c (n+1)‖ ≤ K →
      ∃ j < n, dist (critical j c) (critical n c) < ε*‖critical n c‖ := by
  obtain ⟨δ,d,h⟩ := a.angular s e 1 (half_pos k)
  refine ⟨δ,d,?_⟩
  intro n p q b
  have y : ‖critical n c‖ * ‖mulAt c c n‖ ≤ K/2 := by
    rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at b
    change ‖critical n c‖ * ‖dyn c n‖ ≤ K/2
    linarith only [b]
  obtain ⟨j,t,w⟩ := h (norm_pos_iff.mpr (s.no_center n)) p (critical_eq n c).symm
    (fun i m ↦ by rw [← critical_eq];exact q i m) (by simp) y
  exact ⟨j,t,by rw [critical_eq j c];exact w⟩

public theorem coverage_of_record_separation (s : InfiniteReturns c) (h : ¬PersistentPairs c)
    (e : 0 < ε) (k : 0 < K)
    (b : ∀ δ : ℝ, 0 < δ → ∃ n, ‖critical n c‖ < δ ∧
      (∀ j < n, ‖critical n c‖ ≤ ‖critical j c‖) ∧ ‖dyn c (n+1)‖ ≤ K ∧
      ∀ j < n, ε * ‖critical n c‖ ≤ dist (critical j c) (critical n c)) :
    Ample c := by
  by_contra y
  have a := (failure_cases s y).resolve_left h
  obtain ⟨δ,d,q⟩ := a.record_near s e k
  obtain ⟨n,t,o,u,v⟩ := b δ d
  obtain ⟨j,l,w⟩ := q t o u
  exact w.not_ge (v _ l)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
