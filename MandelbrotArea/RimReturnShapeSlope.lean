module

public import MandelbrotArea.RimReturnEarly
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
# Compact and boundary estimates on noncircular inverse domains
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

public lemma Missing.shape_slope (a : Missing c) (y : 1 ≤ T) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L i f g}, 0 < L → L < δ → Chart c L i f g → (∀ j < i, L ≤ ‖(quad c)^[j] (g 0)‖) →
      dist (g 0) c ≤ (T*L)^2 → ‖deriv g 0‖ ≤ ε*L^2 := by
  have t := zero_lt_one.trans_le y
  have e : ¬Repeats c (2048*T/ε) T := fun z ↦ a ⟨_,_,by positivity,y,z⟩
  unfold Repeats at e
  push Not at e
  obtain ⟨δ,m,h⟩ := e
  refine ⟨δ/T,by positivity,?_⟩
  intro L i f g u v w l z
  obtain ⟨x,j⟩ := Ramified.root c (g 0)
  have q : ‖x‖ ≤ T * L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [(square_phase i j).1,← dist_eq_norm,dist_comm]
    exact z
  have H : 2048*T/ε < ‖mulAt c x (i+1)‖ := by
    refine lt_of_not_ge fun o ↦ h _ (Nat.succ_pos i) x
      (q.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ t).mp v)) ⟨?_,?_,o⟩
    · rw [iterate_succ_apply,j,w.solves 0 origin,w.base]
    rintro (_|b₀) r
    · rw [iterate_zero_apply]
      exact le_mul_of_one_le_left (norm_nonneg _) y
    rw [iterate_succ_apply,j]
    exact q.trans (mul_le_mul_of_nonneg_left (l b₀ (by omega)) t.le)

  have Q : ‖mulAt c x (i+1)‖ * ‖deriv g 0‖ ≤ 2 * ‖x‖ * (1024*L) := by
    rw [View.root_weight j,mul_assoc,w.slope origin]
    exact mul_le_mul_of_nonneg_left (origin_bound w.target w.bound w.base) (by positivity)
  have M := mul_le_mul_of_nonneg_right ((div_lt_iff₀ p).mp H).le (norm_nonneg (deriv g 0))
  apply le_of_mul_le_mul_left _ (show 0 < 2048*T by positivity)
  linarith only [M,mul_le_mul_of_nonneg_right Q p.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q u.le) p.le]

public lemma shape_distance (s : InfiniteReturns c) (b : 0 < L)
    (a : Chart c L m f g) (u : r < 1) (w : ‖v‖ ≤ r)
    (e : dist (g v) c ≤ (C*L)^2) :
    dist (g 0) c ≤ (stretch r * (C^2+2048^2)+2048^2) * L^2 := by
  obtain ⟨y,q,h⟩ := Backward.protected_point a b (no_short s _ _ le_rfl)
  have p := (a.source.opposite q (w.trans_lt u)).trans
    (mul_le_mul_of_nonneg_right (stretch_mono (norm_nonneg _) w u) dist_nonneg)
  have k : 0 ≤ stretch r := sq_nonneg _
  have D := h.le
  have M : dist (g v) y ≤ (C*L)^2 + (2048*L)^2 :=
    (dist_triangle_right _ _ _).trans (add_le_add e D)
  linarith only [dist_triangle (g 0) y c,D,p,mul_le_mul_of_nonneg_left M k]


/-- A small displacement at a marked point implies a uniformly
vanishing derivative at the center, for every target shape. -/
public theorem Missing.shape_close (a : Missing c) (s : InfiniteReturns c)
    (u : r < 1) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i f g v}, 0 < R → R < δ → Chart c R i f g →
      (∀ j < i, R ≤ ‖(quad c)^[j] (g 0)‖) →
      ‖v‖ ≤ r → dist (g v) c ≤ (C*R)^2 → ‖deriv g 0‖ ≤ ε*R^2 := by
  let T := stretch r * (C^2+2048^2)+2048^2
  have b : 0 ≤ stretch r := sq_nonneg _
  have y : 1 ≤ T := by
    unfold T
    have w : 0 ≤ stretch r * (C^2+2048^2) := by positivity
    linarith only [w]
  obtain ⟨δ,d,h⟩ := a.shape_slope y p
  refine ⟨δ,d,?_⟩
  intro R i f g v o e k l m q
  apply h o e k l
  rw [mul_pow]
  exact (shape_distance s o k u m q).trans
    (mul_le_mul_of_nonneg_right (by nlinarith only [y] : T ≤ T^2) (sq_nonneg _))

public theorem Missing.shape_rim (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i f g v}, 0 < R → R < δ → Chart c R i f g →
      (∀ j < i, R ≤ ‖(quad c)^[j] (g 0)‖) →
      R^2 ≤ dist (g 0) c → g v = c → 1 - ‖v‖ ≤ β^2 := by
  let r := 1 - β^2
  have u : r < 1 := sub_lt_self _ (sq_pos_of_pos p)
  have b := sub_pos.mpr u
  obtain ⟨δ,d,h⟩ := a.shape_close s u 0 (show 0 < (1-r)^2/2 by positivity)
  refine ⟨δ,d,?_⟩
  intro R i f g v o e k l m q
  by_contra! t
  have z : ‖v‖ ≤ r := by unfold r;linarith only [t]
  have w := (small_move k.source u z).trans (h o e k l z (by simp [q]))
  rw [q,dist_comm] at w
  linarith only [w,mul_le_mul_of_nonneg_left m (sq_nonneg (1-r)),
    mul_pos (sq_pos_of_pos b) (sq_pos_of_pos o)]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
