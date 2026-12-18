module

public import MandelbrotArea.RimReturnAlign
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
# Univalent inverses for first entrances with any fixed margin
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

/-- Pull an orbit ending in the inner disk all the way back. At each
step, separation for the original marked point passes to separation
for the central inverse orbit. -/
public theorem Missing.entry (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : r < 1) (p : 0 < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x v}, 0 < L → L < δ → ‖v‖ ≤ r →
      (quad c)^[m] x = linear (α*L) v → (∀ j < m, A*L ≤ ‖(quad c)^[j] x‖) →
      ∃ g, Chart c (α*L) m (linear (α*L)) g ∧ g v = x ∧
        ∀ j < m, L ≤ ‖(quad c)^[j] (g 0)‖ := by
  obtain ⟨δ,u₁,h⟩ := a.hidden s one_pos p q
  obtain ⟨ε,u₂,d⟩ := a.stays t u
  refine ⟨min δ ε,lt_min u₁ u₂,?_⟩
  intro L m x v o w k e y
  have v₀ : v ∈ disk := mem_ball_zero_iff.mpr (k.trans_lt u)
  have l : 0 < α*L := by positivity
  have z : α*L ≤ L := mul_le_of_le_one_left o.le q.le
  induction m generalizing x with
  | zero =>
    rw [iterate_zero_apply] at e
    exact ⟨_,(initial c l).1,e.symm,fun _ b ↦ by omega⟩
  | succ m ih =>
    rw [iterate_succ_apply] at e
    obtain ⟨g,b,j,n⟩ := ih e (fun i f ↦ by
      rw [← iterate_succ_apply]
      exact y _ (by omega))
    have T := zero_lt_one.trans t
    have D : (A*L)^2 ≤ dist (g v) c := by
      rw [j,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
      exact pow_le_pow_left₀ (by positivity) (y 0 (Nat.succ_pos _)) _
    have M := d o (lt_min_iff.mp w).2 l z b n k D
    have H := h o (lt_min_iff.mp w).1 ((b.solves 0 origin).trans b.base) n
      (by rw [one_mul];exact M)
    obtain ⟨G,B,J,Q⟩ := lift_point b (alignment b l H) v₀ j
    refine ⟨G,B,J,?_⟩
    rintro (_|i) f
    · rw [iterate_zero_apply]
      rw [← Q,quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at M
      exact le_of_sq_le_sq M (norm_nonneg _)
    rw [iterate_succ_apply,Q]
    exact n i (by omega)

/-- In physical coordinates the same inverse takes both zero and the
given endpoint to preimages with uniformly separated intermediate images. -/
public theorem Missing.entrance (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : r < 1) (p : 0 < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x}, 0 < L → L < δ →
      ‖(quad c)^[m] x‖ ≤ r * (α*L) → (∀ j < m, A*L ≤ ‖(quad c)^[j] x‖) →
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 (α*L)) ∧
        G ((quad c)^[m] x) = x ∧ (∀ z ∈ ball 0 (α*L), (quad c)^[m] (G z) = z) ∧
        ∀ j < m, L ≤ ‖(quad c)^[j] (G 0)‖ := by
  obtain ⟨δ,y,h⟩ := a.entry s t u p q
  refine ⟨δ,y,?_⟩
  intro L m x l o v z
  have b : 0 < α*L := by positivity
  have e : ‖(quad c)^[m] x / ((α*L:ℝ):ℂ)‖ ≤ r := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,div_le_iff₀ b]
    exact v
  obtain ⟨g,k,j,n⟩ := h l o e (by
    rw [linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.ne')]) z
  refine ⟨branch (α*L) g,?_,j,?_,by simpa only [branch,zero_div] using n⟩
  · exact fun x d ↦ (k.source.ana _ (normal b d)).comp (f:=fun y : ℂ ↦ y/((α*L:ℝ):ℂ))
      (analyticAt_id.div_const (x:=x))
  intro z d
  rw [branch,k.solves _ (normal b d),linear,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.ne')]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
