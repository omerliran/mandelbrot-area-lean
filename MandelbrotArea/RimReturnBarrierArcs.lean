module

public import MandelbrotArea.RimReturnBarrierBand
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
# A family of curves separating distinct nearby preimages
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

@[expose] public def arc (t x : ℝ) : ℂ := ⟨x,t*x*(1-x)⟩

public lemma arc_continuous (t : ℝ) : Continuous (arc t) := by
  have h : arc t = fun u : ℝ ↦ (u:ℂ) + ((t*u*(1-u):ℝ) : ℂ)*Complex.I := by
    funext u
    apply Complex.ext <;> simp [arc]
  rw [h]
  exact Complex.continuous_ofReal.add ((Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))).mul
    continuous_const)

public lemma ends {t u : ℝ} (a : t ∈ Icc (0:ℝ) 1) (b : u ∈ Icc (0:ℝ) 1) :
    ‖arc t u‖ ≤ 2*u ∧ ‖arc t u - 1‖ ≤ 2*(1-u) := by
  have e := mul_nonneg a.1 b.1
  have f := mul_nonneg e (sub_nonneg.mpr b.2)
  have p := mul_le_of_le_one_left b.1 a.2
  have q := mul_le_of_le_one_right e (show 1-u ≤ 1 by linarith only [b.1])
  have w := mul_le_of_le_one_left (sub_nonneg.mpr b.2) (p.trans b.2)
  constructor
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |u|+|t*u*(1-u)| ≤ _
    rw [abs_of_nonneg f,abs_of_nonneg b.1]
    linarith only [p,q]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero]
  change |u-1|+|t*u*(1-u)| ≤ _
  rw [abs_of_nonneg f,abs_of_nonpos (sub_nonpos.mpr b.2)]
  linarith only [w]

public lemma apart {s t u v : ℝ} (a : t ∈ Icc (0:ℝ) 1)
    (b : u ∈ Icc (0:ℝ) 1) (d : v ∈ Icc (0:ℝ) 1) :
    (t-s)*u*(1-u) ≤ 2*dist (arc s u) (arc t v) := by
  rw [dist_eq_norm]
  have p := Complex.abs_re_le_norm (arc s u-arc t v)
  have q := Complex.abs_im_le_norm (arc s u-arc t v)
  rw [Complex.sub_re] at p
  rw [Complex.sub_im] at q
  change |u-v| ≤ _ at p
  change |s*u*(1-u)-t*v*(1-v)| ≤ _ at q
  have F := (neg_le_abs _).trans q
  have l : t*(u-v)*(1-u-v) ≤ ‖arc s u-arc t v‖ := by
    have z : |1-u-v| ≤ 1 := abs_le.mpr ⟨by linarith only [b.2,d.2],
      by linarith only [b.1,d.1]⟩
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg a.1]
    exact (mul_le_of_le_one_right (mul_nonneg a.1 (abs_nonneg _)) z).trans
      ((mul_le_of_le_one_left (abs_nonneg _) a.2).trans p)
  linarith only [F,l]

public lemma path (s : InfiniteReturns c) (e : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n}, ‖dyn c (n+1)‖ < δ →
      ∀ t ∈ Icc (0:ℝ) 1, ∃ j ≤ 2*n+1, ∃ z, (quad c)^[j] z = 0 ∧
      ∃ u ∈ Icc (0:ℝ) 1, dist z (c + (critical (n+1) c-c)*arc t u)
        < η*‖critical n c‖^2 := by
  obtain ⟨δ,d,h⟩ := separates s e
  refine ⟨δ,d,?_⟩
  intro n l t p
  let F := fun u ↦ c + (critical (n+1) c-c)*arc t u
  let U := F '' Icc (0:ℝ) 1
  have b : IsPreconnected U := isPreconnected_Icc.image _
    (continuous_const.add (continuous_const.mul (arc_continuous t))).continuousOn
  have C : c ∈ U := by
    refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    have E : arc t 0 = 0 := by apply Complex.ext <;> simp [arc]
    simp [F,E]
  have W : critical (n+1) c ∈ U := by
    refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    have E : arc t 1 = 1 := by apply Complex.ext <;> simp [arc]
    simp [F,E]
  have B : U ⊆ closedBall c (256*‖critical n c‖^2) := by
    rintro _ ⟨u,q,rfl⟩
    have H : ‖critical (n+1) c-c‖ = ‖critical n c‖^2 := by
      rw [critical_eq,iterate_succ_apply',← critical_eq,quad,add_sub_cancel_right,norm_pow]
    unfold F
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul,H,mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((ends p q).1.trans (by linarith only [q.2])) (sq_nonneg _)
  obtain ⟨j,m,z,⟨_,⟨u,q,rfl⟩,w⟩,f⟩ := h l b C W B
  exact ⟨j,m,z,f,u,q,w⟩

end Barrier

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
