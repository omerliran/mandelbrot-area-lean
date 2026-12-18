module

public import MandelbrotArea.RimReturnRatio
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
# Diameter of a connected first-entrance pullback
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

/-- A single marked point selects the entire connected pullback. -/
public lemma branch_contains (h : Chart c d m (linear d) g) (p : 0 < d)
    (u : r < 1) (a : IsPreconnected S)
    (f : MapsTo ((quad c)^[m]) S (ball 0 (r*d))) (b : x ∈ S)
    (l : x ∈ g '' disk) : S ⊆ g '' closedBall 0 r := by
  have k : closedBall (0:ℂ) r ⊆ disk := closedBall_subset_ball u
  have y : IsOpen (g '' ball 0 r) := (DiskMap.of_bij h.source.ana
    ⟨mapsTo_image _ _,h.source.inj,surjOn_image _ _⟩).openImage _ isOpen_ball
      (ball_subset_ball u.le)
  have e : closure (g '' ball 0 r) ⊆ g '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn
        (h.source.ana.continuousOn.mono k)).isClosed
  have z (v : ℂ) (j : v ∈ S) (t : v ∈ g '' disk) : v ∈ g '' ball 0 r := by
    obtain ⟨w,n,rfl⟩ := t
    have q := mem_ball_zero_iff.mp (f j)
    rw [h.solves _ n,norm_linear p,mul_comm r] at q
    exact ⟨w,mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_left q p.le),rfl⟩
  exact (a.subset_of_closure_inter_subset y ⟨_,b,z _ b l⟩
    (fun v t ↦ z _ t.2 (image_mono k (e t.1)))).trans (image_mono ball_subset_closedBall)

/-- The point near c need not be the marked point. -/
public lemma Missing.diameter (a : Missing c) (s : InfiniteReturns c)
    (u : r < 1) (C : ℝ) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L d m g S}, 0 < L → L < δ → 0 < d → d ≤ L →
      Chart c d m (linear d) g → (∀ j < m, L ≤ ‖(quad c)^[j] (g 0)‖) →
      S ⊆ g '' closedBall 0 r → (∃ y ∈ S, dist y c ≤ (C*L)^2) →
      Narrow S (ε*L^2) := by
  let T := stretch r * (C^2+2048^2)+2048^2
  have b : 0 ≤ stretch r := sq_nonneg _
  have t : 1 ≤ T := by
    unfold T
    have w : 0 ≤ stretch r * (C^2+2048^2) := by positivity
    linarith only [w]
  have l := sub_pos.mpr u
  obtain ⟨δ,d,h⟩ := a.slopes t (show 0 < (1-r)^2 * ε / 4 by positivity)
  refine ⟨δ,d,?_⟩
  intro L D m g S o f j y H k V w
  obtain ⟨x,b₀,e⟩ := w
  obtain ⟨v,b₁,rfl⟩ := V b₀
  have d₀ : dist (g 0) c ≤ (T*L)^2 := by
    rw [mul_pow]
    exact (center_distance s j y H u (mem_closedBall_zero_iff.mp b₁) e).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [t] : T ≤ T^2) (sq_nonneg _))
  have X := h o f j y H k d₀
  have A (v : ℂ) (w : v ∈ S) : dist v (g 0) ≤ ε * L^2/4 := by
    obtain ⟨w,U,rfl⟩ := V w
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos l)
    exact ((small_move H.source u (mem_closedBall_zero_iff.mp U)).trans X).trans_eq (by ring)
  intro z m w i
  exact (dist_triangle_right z w (g 0)).trans_lt (by
    linarith only [A z m,A w i,show 0 < ε*L^2 by positivity])

public theorem Missing.first_diameter (a : Missing c) (s : InfiniteReturns c)
    (t : 1 < A) (u : r < 1) (p : 0 < α) (q : α < 1)
    (C : ℝ) (k : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {L m x S}, 0 < L → L < δ → IsPreconnected S → x ∈ S →
      MapsTo ((quad c)^[m]) S (ball 0 (r*(α*L))) →
      (∀ j < m, A*L ≤ ‖(quad c)^[j] x‖) →
      (∃ y ∈ S, dist y c ≤ (C*L)^2) → Narrow S (ε*L^2) := by
  obtain ⟨δ,z,h⟩ := a.entry s t u p q
  obtain ⟨γ,w,b⟩ := a.diameter s u C k
  refine ⟨min δ γ,lt_min z w,?_⟩
  intro L m x S l o d j f y e
  have p₀ : 0 < α*L := by positivity
  have v : ‖(quad c)^[m] x / ((α*L:ℝ):ℂ)‖ ≤ r := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p₀.le,div_le_iff₀ p₀]
    exact (mem_ball_zero_iff.mp (f j)).le
  obtain ⟨g,H,J,M⟩ := h l (lt_min_iff.mp o).1 v (by
    rw [linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p₀.ne')]) y
  have B := branch_contains H p₀ u d f j ⟨_,mem_ball_zero_iff.mpr (v.trans_lt u),J⟩
  exact b l (lt_min_iff.mp o).2 p₀ (mul_le_of_le_one_left l.le q.le) H M B e

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
