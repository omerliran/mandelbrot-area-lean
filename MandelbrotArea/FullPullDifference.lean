module

public import MandelbrotArea.FullPullShorten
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
# Separation at differences of stopping times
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

variable {d e : ℝ}

namespace Stop
variable (st : Stop c S n i d g)
include st

public lemma relative (a : Contraction.First c R τ n S) (p : R ≤ d)
    (b : 0 < ‖critical i c‖) (t : r < 1) (k : ‖x‖ ≤ r*‖critical i c‖) :
    dist (branch d g x) c ≤ stretch r * dist (g 0) c ∧
    dist (g 0) c ≤ stretch r * dist (branch d g x) c := by
  let m := ‖critical i c‖
  have u : ‖x/(m:ℂ)‖ ≤ r := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg b.le,div_le_iff₀ b]
    exact k
  have f := (st.shorten a p b (st.position a p).le).source
  have v := st.omits a p b le_rfl
  have h := stretch_mono (norm_nonneg _) u t
  have z := (f.outside v (u.trans_lt t)).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  have y := (f.opposite v (u.trans_lt t)).trans (mul_le_mul_of_nonneg_right h dist_nonneg)
  have j : resize d m g (x/(m:ℂ)) = branch d g x := by
    rw [resize,comp_apply,linear,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b.ne')]
  have e : resize d m g 0 = g 0 := by simp [resize,branch,linear]
  rw [j,e] at z y
  exact ⟨z,y⟩

public theorem difference (w : Stop c S n j e f) (a : Contraction.First c R τ n S)
    (p : R ≤ d) (q : R ≤ e) (l : i < j) (t : r < 1)
    (k : ‖critical j c‖ ≤ r*‖critical i c‖) :
    size c (j-i)^2 ≤ stretch r * dist (g 0) c ∧
    dist (g 0) c ≤ stretch r * size c (j-i)^2 := by
  have h := st.relative a p ((a.pos.trans_le q).trans_le (st.time w a p q l)) t k
  rwa [st.value w a p q l.le,distance] at h

public theorem separated (a : Contraction.First c R τ n S)
    (p : R ≤ d) (l : i < n) (t : r < 1) (k : R ≤ r*‖critical i c‖) :
    R^2 ≤ stretch r * dist (g 0) c := by
  have b : 0 < ‖critical i c‖ := (norm_nonneg _).lt_of_ne fun z ↦ by
    rw [← z,mul_zero] at k
    exact a.pos.not_ge k
  obtain ⟨x,m,u⟩ := Interior.witness a (by omega : n-i-1 < n)
  obtain ⟨v,h,e⟩ := st.covers (mem_image_of_mem ((quad c)^[n-i]) m)
  have c₁ := st.identify (a.pos.trans_le p) (show (quad c)^[n-i] x ∈ g '' disk from ⟨_,h,e⟩)
  rw [← iterate_add_apply,Nat.add_sub_of_le st.le] at c₁
  have y := st.relative a p b t ((mem_ball_zero_iff.mp (a.wide.2.2.1 m)).le.trans k)
  rw [c₁,show n-i = n-i-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,
    add_sub_cancel_right,norm_pow] at y
  exact (pow_le_pow_left₀ a.pos.le u 2).trans y.1

end Stop

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
