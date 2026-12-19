module

public import MandelbrotArea.RimReturnExteriorFirst
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# Two fixed critical preimages exclude all remaining central encounters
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

public structure Gate (c x y : ℂ) (n : ℕ) (K r T R M : ℝ) : Prop where
  param : ‖c‖ ≤ 2
  room : Room c n K r T
  roots : Roots c x y K n
  small : 1024*R ≤ 4
  deep : 1024*R+‖critical n c‖ < T*‖critical n c‖/4
  core : (1+2*K)*‖critical n c‖ < R
  margin : r ≤ M
  far : 1000*(priceCap (40*K^2)+K)*‖critical n c‖^2 < M

namespace Gate
variable (H₁ : Gate c x y n K r T R M)
include H₁

public lemma after (h : Chart c R i f g) (j : u ∈ disk)
    (d : M ≤ dist (g u) c) (m : v ∈ disk) (e : g v = c) : n < i := by
  have b := mem_ball_zero_iff.mp (h.bound m)
  rw [← h.critical_value m e] at b
  rcases lt_trichotomy i n with l|rfl|l
  · linarith only [H₁.deep,b,H₁.room.land.far _ l,H₁.room.land.width,
      norm_nonneg (critical n c)]
  · exact False.elim <| (H₁.room.central H₁.deep h m e j).not_ge (H₁.margin.trans d)
  exact l

public lemma separated (h : Chart c R i f g) (j : u ∈ ball (0:ℂ) (1/64))
    (d : M ≤ dist (g u) c) (l : n < i) :
    priceCap (40*K^2)*‖critical n c‖^2 < dist (g 0) c := by
  have a := avoids_earlier h l H₁.roots.first
  have q := mem_ball_zero_iff.mp j
  have o := (h.source.outside a (q.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (Periods.Backward.inner_stretch q.le) dist_nonneg)
  have k := H₁.room.scale.one
  have w : 1 ≤ 40*K^2 := by nlinarith only [k]
  linarith only [H₁.far,d,o,H₁.roots.short,dist_triangle (g u) x c,
    dist_triangle_right (g 0) x c,mul_le_mul_of_nonneg_right k (sq_nonneg ‖critical n c‖),
    mul_le_mul_of_nonneg_right (cap_one w) (sq_nonneg ‖critical n c‖),sq_nonneg ‖critical n c‖]

public lemma after_twice (h : Chart c R i f g) (a : 512*R ≤ ‖deriv f 0‖)
    (j : u ∈ ball (0:ℂ) (1/64)) (d : M ≤ dist (g u) c)
    (m : v ∈ disk) (e : g v = c) : n+(n+1) < i := by
  have l := H₁.after h (ball_subset_ball (by norm_num : (1:ℝ)/64 ≤ 1) j) d m e
  have b := mem_ball_zero_iff.mp (h.bound m)
  rw [← h.critical_value m e] at b
  rcases lt_trichotomy i (n+(n+1)) with o|rfl|o
  · have t := H₁.room.prior (i:=i-(n+1)) (by omega)
    rw [Nat.sub_add_cancel l] at t
    linarith only [H₁.deep,b,t,H₁.room.land.width,norm_nonneg (critical n c)]
  · have p : 0 < R := (norm_nonneg _).trans_lt (H₁.room.twice.trans_lt H₁.core)
    have y₀ : f v ∈ ball 0 R := by
      rw [mem_ball_zero_iff,← h.critical_value m e]
      exact H₁.room.twice.trans_lt H₁.core
    obtain ⟨z,v₀,q⟩ := on_inner h.target h.base (by linarith only [p,a]) y₀
    have k := h.target.inj (ball_subset_ball (by norm_num : (1:ℝ)/64 ≤ 1) v₀) m q
    subst z
    have F := avoids_earlier h l H₁.roots.first
    have w := mem_ball_zero_iff.mp v₀
    have f₀ := (h.source.opposite F (w.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (Periods.Backward.inner_stretch w.le) dist_nonneg)
    rw [e,dist_comm c] at f₀
    have o₀ := mem_ball_zero_iff.mp j
    have L := (h.source.outside F (o₀.trans (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (Periods.Backward.inner_stretch o₀.le) dist_nonneg)
    have p₀ := H₁.room.scale.one
    have y₁ : 1 ≤ 40*K^2 := by nlinarith only [p₀]
    linarith only [H₁.far,d,H₁.roots.short,f₀,L,dist_triangle (g u) x c,
      mul_le_mul_of_nonneg_right p₀ (sq_nonneg ‖critical n c‖),
      mul_le_mul_of_nonneg_right (cap_one y₁) (sq_nonneg ‖critical n c‖),sq_nonneg ‖critical n c‖]
  exact o

public theorem ready : Ready c x y (40*K^2) (‖critical n c‖^2) R M := by
  intro i f g u v h a j d m e
  have l := H₁.after_twice h a j d m e
  refine ⟨⟨_,h⟩,m,e,?_,H₁.separated h j d (by omega)⟩
  intro z s
  refine ⟨mem_ball_zero_iff.mpr ?_,fun q ↦
    avoids_earlier h (by omega : n < i) H₁.roots.first ⟨z,s,q⟩,
    fun q ↦ avoids_earlier h l H₁.roots.second ⟨z,s,q⟩⟩
  have L := (mem_ball_zero_iff.mp (h.bound s)).trans_le H₁.small
  rw [← h.solves z s] at L
  exact Flight.backward H₁.param (Nat.zero_le i) L

end Gate

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
