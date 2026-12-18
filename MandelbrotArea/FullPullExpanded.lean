module

public import MandelbrotArea.FullPullHit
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
# An encounter anywhere in the enlarged interior gives a bounded preimage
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

variable {d : ℝ}

public lemma trace_rises (a : Contraction.First c R τ n S) (b : i ≤ n) (l : j < i) :
    ∃ y ∈ insert c (trace c S n i), R ≤ ‖(quad c)^[j] y‖ := by
  obtain ⟨x,m,p⟩ := Interior.witness a (by omega : j+(n-i) < n)
  rw [iterate_add_apply] at p
  exact ⟨(quad c)^[n-i] x,mem_insert_of_mem c (mem_image_of_mem ((quad c)^[n-i]) m),p⟩

public theorem Stop.marked (st : Stop c S n i d g)
    (s : InfiniteReturns c) (a : Contraction.First c R τ n S) (b : τ ≤ 1/8)
    (k : 1 ≤ L) (p : R ≤ d) (q : d ≤ L*R)
    (l : 0 ≤ r) (u : r < 1) (m : R ≤ d*r) (o : ‖critical i c‖ ≤ d*r)
    (t : 0 < T) (y : 0 ≤ D) (h : 1 ≤ T*D)
    (e : 36*(1+stretch r) ≤ 25*T^2) (v : stretch r ≤ D^2) :
    ∃ z, quad c z = g 0 ∧ ‖z‖ ≤ T*d ∧ Slow c z (i+1) (4*T/((1-r)^2*(τ/L^2))) (T*D*L) := by
  have H := st.central a p l u m o
  have P := a.pos.trans_le p
  have C := a.rate
  have hL := zero_lt_one.trans_le k
  obtain ⟨z,j⟩ := Ramified.root c (g 0)
  have x := H.size s j t.le e
  have g₁ : ∃ w ∈ insert c (trace c S n i), τ/L^2*d^2 ≤ dist w c := by
    obtain ⟨w,d₁,b₁⟩ := spread a b st.le
    refine ⟨w,mem_insert_of_mem c d₁,lt_of_le_of_lt ?_ b₁ |>.le⟩
    calc
      _ ≤ τ/L^2*(L*R)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ P.le q 2) (by positivity)
      _ = _ := by field_simp
  refine ⟨z,j,x,?_,?_,H.derivative g₁ (by positivity) j x⟩
  · rw [iterate_succ_apply,j,H.chart.solves _ Charts.center_mem,H.chart.base]
  rintro (_|b₁) s₁
  · rw [iterate_zero_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h k)
  rw [iterate_succ_apply,j]
  have o₁ := H.guard_from (by omega : b₁ < i) a.pos (trace_rises a st.le (by omega : b₁ < i))
  have o₂ : R ≤ D*‖(quad c)^[b₁] (g 0)‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg y (norm_nonneg _))
    rw [mul_pow]
    exact o₁.trans (mul_le_mul_of_nonneg_right v (sq_nonneg _))
  exact x.trans ((mul_le_mul_of_nonneg_left
    (q.trans (mul_le_mul_of_nonneg_left o₂ hL.le)) t.le).trans_eq (by ring))

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
