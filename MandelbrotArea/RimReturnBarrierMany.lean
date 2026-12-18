module

public import MandelbrotArea.RimReturnBarrierSpread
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
# Many separated preimages between the critical value and a slow return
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

namespace Barrier

public lemma lens {t u : ℝ} (a : t ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1) :
    ‖arc t u‖ ≤ 1 ∧ ‖arc t u-1‖ ≤ 1 := by
  have e := mul_nonneg a.1 b.1
  have f := mul_nonneg e (sub_nonneg.mpr b.2)
  have p := mul_le_of_le_one_left b.1 a.2
  have q := mul_le_of_le_one_right e (show 1-u ≤ 1 by linarith only [b.1])
  have w := mul_le_of_le_one_left (sub_nonneg.mpr b.2) (p.trans b.2)
  constructor
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |u|+|t*u*(1-u)| ≤ _
    rw [abs_of_nonneg f,abs_of_nonneg b.1]
    linarith only [w]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  change |u-1|+|t*u*(1-u)| ≤ _
  rw [abs_of_nonneg f,abs_of_nonpos (sub_nonpos.mpr b.2)]
  linarith only [p,q]

public lemma within {s u : ℝ} (a : s ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1)
    (r : 0 < R) (h : ‖x-c‖ = R)
    (w : dist z (c + (x-c)*arc s u) < η*R) :
    dist z c < (1+η)*R ∧ dist z x < (1+η)*R := by
  have f := dist_triangle z (c + (x-c)*arc s u) c
  have g := dist_triangle z (c + (x-c)*arc s u) x
  have A : dist (c + (x-c)*arc s u) c = R*‖arc s u‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,h]
  have B : dist (c + (x-c)*arc s u) x = R*‖arc s u-1‖ := by
    rw [dist_eq_norm,show c+(x-c)*arc s u-x = (x-c)*(arc s u-1) by ring,norm_mul,h]
  constructor
  · linarith only [f,A,w,mul_le_mul_of_nonneg_left (lens a b).1 r.le]
  linarith only [g,B,w,mul_le_mul_of_nonneg_left (lens a b).2 r.le]

public theorem many (s : InfiniteReturns c) (e : 0 < ε) (N : ℕ) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ 2*η ≤ ε ∧ ∀ {n}, ‖dyn c (n+1)‖ < δ →
      (∀ j ≤ 2*n+1, ∀ z, (quad c)^[j] z = 0 →
        ε*‖critical n c‖^2 ≤ dist z c ∧ ε*‖critical n c‖^2 ≤ dist z (critical (n+1) c)) →
      ∃ z : Fin N → ℂ, (∀ i, (∃ j ≤ 2*n+1, (quad c)^[j] (z i) = 0) ∧
        dist (z i) c < (1+η)*‖critical n c‖^2 ∧
        dist (z i) (critical (n+1) c) < (1+η)*‖critical n c‖^2) ∧
        ∀ i k, i < k → 2*η*‖critical n c‖^2 < dist (z i) (z k) := by
  let A : ℝ := N+1
  let η := min (ε/2) ((1/A)*ε^2/128)
  have a : 0 < A := by unfold A; positivity
  have b : 0 < η := by unfold η; positivity
  have k : 2*η ≤ ε := by unfold η; linarith only [min_le_left (ε/2) ((1/A)*ε^2/128)]
  obtain ⟨δ,r,h⟩ := path s b
  refine ⟨δ,η,r,b,k,?_⟩
  intro n p w
  let t := fun i : Fin N ↦ (i.val:ℝ)/A
  have v (i : Fin N) : t i ∈ Icc (0:ℝ) 1 := by
    have L : (i.val:ℝ) < N := by exact_mod_cast i.isLt
    refine ⟨div_nonneg (Nat.cast_nonneg _) a.le,(div_le_iff₀ a).mpr ?_⟩
    unfold A
    linarith only [L]
  have H : 0 < ‖critical n c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (s.no_center n))
  have E : ‖critical (n+1) c-c‖ = ‖critical n c‖^2 := by
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,add_sub_cancel_right,norm_pow]
  choose j J z Z u U L using fun i ↦ h p (t i) (v i)
  refine ⟨z,fun i ↦ ⟨⟨j i,J i,Z i⟩,within (v i) (U i) H E (L i)⟩,?_⟩
  intro i l d
  obtain ⟨F,G⟩ := w (j i) (J i) (z i) (Z i)
  have Q : 1/A ≤ t l-t i := by
    unfold t
    rw [← sub_div,div_le_div_iff_of_pos_right a,le_sub_iff_add_le]
    exact_mod_cast (by have := Fin.lt_def.mp d; omega : 1+i.val ≤ l.val)
  have W := (show 0 < 1/A by positivity).trans_le Q
  exact spread (v i) (U i) (v l) (U l) H E F G (L i) (L l) e k W.le (by
    unfold η
    linarith only [min_le_right (ε/2) ((1/A)*ε^2/128),
      mul_le_mul_of_nonneg_right Q (sq_nonneg ε)])

end Barrier

/-- If the return slope escapes a fixed compact interval, a preimage
lies in the enlarged lens between the critical value and its return. -/
public theorem Barrier.extreme (s : InfiniteReturns c) (e : 0 < η) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {n},
      (‖dyn c (n+1)‖ < δ ∨ M < ‖dyn c (n+1)‖) →
      ∃ j ≤ 2*n+1, ∃ z, (quad c)^[j] z = 0 ∧
        dist z c < (1+η)*‖critical n c‖^2 ∧
        dist z (critical (n+1) c) < (1+η)*‖critical n c‖^2 := by
  obtain ⟨δ,p,h⟩ := Barrier.path s e
  obtain ⟨M,m,g⟩ := Barrier.high s e
  refine ⟨δ,M,p,m,?_⟩
  intro n w
  have b : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have H : 0 < ‖critical n c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (s.no_center n))
  have E : ‖critical (n+1) c-c‖ = ‖critical n c‖^2 := by
    rw [critical_eq,iterate_succ_apply',← critical_eq,quad,add_sub_cancel_right,norm_pow]
  rcases w with l|l
  · obtain ⟨j,q,z,d,u,U,L⟩ := h l 0 b
    exact ⟨j,q,z,d,Barrier.within b U H E L⟩
  obtain ⟨j,q,z,v,d⟩ := g l
  refine ⟨j,q,z,d,Barrier.within b b H E ?_⟩
  have f : Barrier.arc 0 0 = 0 := by apply Complex.ext <;> simp [Barrier.arc]
  simpa [f] using mem_ball.mp v

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
