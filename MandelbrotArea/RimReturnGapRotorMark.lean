module

public import MandelbrotArea.RimReturnGapRotorReach
import Ray.Analytic.Log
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
# A uniformly separated marked orbit in the moving scale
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

public lemma marking (h : Guided c n k L η) (s : NoShort c (k+1)) :
    ∃ y, (quad c)^[k] y = 0 ∧
    ∀ i ≤ k, dist ((quad c)^[i] y) (critical i c) ≤ reach η*‖dyn c i‖*L^2 ∧
      η^4*‖dyn c i‖ ≤ 4096*‖mulAt c y i‖ ∧ η^4*‖mulAt c y i‖ ≤ 4096*‖dyn c i‖ := by
  obtain ⟨_,f,Y,z,_,J,u,U,F,T⟩ := h.chart
  have a := h.small
  have p := h.pos
  let w := (quad c)^[k] (f u)
  have A : 0 < L/2 := by positivity
  have B (i) (q : i < k) : L/2 ≤ dist (critical i c) w := by
    have H := dist_triangle (critical i c) w 0
    rw [dist_zero_right,dist_zero_right] at H
    change ‖w‖ ≤ L/4 at T
    linarith only [H,T,p,h.earlier i q.le]
  obtain ⟨g,G,r⟩ := land A (show (quad c)^[k] (f u) = w from rfl) B
  obtain ⟨v,V,M,_⟩ := G.locate (v:=0) (by
    rw [dist_zero_left];change ‖w‖ ≤ L/4 at T;linarith only [T])
  have W : ‖v‖ ≤ 1/2 := by
    have D := (coord_at G V).2
    rw [M,coord,zero_sub] at D
    rw [← D,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg A.le,div_le_iff₀ A]
    change ‖w‖ ≤ L/4 at T
    linarith only [T]
  refine ⟨g v,M,?_⟩
  intro i l
  refine ⟨following s a p Y z J U F G T r W h.short.le l,?_⟩
  have E := meet_slope Y U F G r W h.short.le l
  rw [z] at E
  exact E

@[expose] public def barrier (η : ℝ) :=
  8*4096*(8192*stretch (1-η)^2)/η^8

public lemma mark_slope (h : Guided c n k L η) (p : m ≤ k)
    (A : η^4*‖dyn c m‖ ≤ 4096*‖mulAt c y m‖)
    (B : η^4*‖mulAt c y k‖ ≤ 4096*‖dyn c k‖) :
    8*‖mulAt c ((quad c)^[m] y) (k-m)‖ * ‖dyn c m‖ * L ≤ barrier η := by
  have a := h.small
  have l := h.pos
  have E : ‖dyn c (k+1)‖ = 2*‖critical k c‖ * ‖dyn c k‖ := by
    change ‖mulAt c c (k+1)‖ = _
    rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,critical_eq]
    rfl
  have J : ‖mulAt c y k‖ =
      ‖mulAt c ((quad c)^[m] y) (k-m)‖ * ‖mulAt c y m‖ := by
    have U := NeutralCycle.weight_add c y (k-m) m
    rw [Nat.sub_add_cancel p] at U
    rw [U,norm_mul]
    rfl
  rw [J] at B
  unfold barrier
  rw [le_div_iff₀ (by positivity)]
  linarith only [h.upper,E,
    mul_le_mul_of_nonneg_right (h.earlier k le_rfl) (norm_nonneg (dyn c k)),
    mul_le_mul_of_nonneg_left B l.le,mul_le_mul_of_nonneg_left A
      (show 0 ≤ η^4 * L * ‖mulAt c ((quad c)^[m] y) (k-m)‖ by positivity)]

public theorem mark (h : Guided c n k L η) (s : InfiniteReturns c) (p : m ≤ k) :
    ∃ z, (quad c)^[k-m] z = 0 ∧ dist z (critical m c) ≤ reach η*‖dyn c m‖*L^2 ∧
      ∀ j, 0 < j → j ≤ k-m → ‖dyn c m‖*L^2 ≤ barrier η*dist ((quad c)^[j] z) z := by
  obtain ⟨y,Y,Q⟩ := marking h (no_short s _)
  have Z := suffix_point Y p
  have B := mark_slope h p (Q m p).2.1 (Q k le_rfl).2.2
  refine ⟨_,Z,(Q _ p).1,?_⟩
  intro j l J
  have V := suffix_point Z J
  have D : (quad c)^[m] y ≠ (quad c)^[j] ((quad c)^[m] y) := by
    intro a
    have W := V
    rw [← a] at W
    exact repeat_excluded s.exceptional_mem.2 (show k-m-j < k-m by omega) W Z
  have U := h.short
  have G := h.spacing (by omega : k-m ≤ k+1) Z (by omega : k-m-j ≤ n) V D
  rw [dist_comm]
  linarith only [mul_le_mul_of_nonneg_left G
    (mul_nonneg (norm_nonneg (dyn c m)) h.pos.le),
    mul_le_mul_of_nonneg_right B
      (dist_nonneg (x:=(quad c)^[m] y) (y:=(quad c)^[j] ((quad c)^[m] y)))]

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
