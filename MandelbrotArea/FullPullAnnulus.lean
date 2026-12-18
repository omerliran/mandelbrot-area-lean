module

public import MandelbrotArea.FullPullExpanded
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
# A critical value in every prescribed annulus along a first pullback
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

public theorem Missing.peripheral (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (l : 1 ≤ L) (u : 0 ≤ r) (v : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n S R i d g}, Contraction.First c R τ n S → R < δ →
      Stop c S n i d g → R ≤ d → d ≤ L*R → R ≤ d*r →
      d*r < ‖critical i c‖ := by
  obtain ⟨T,D,t,y,h,e,m⟩ := constants u v
  have k := zero_lt_one.trans_le l
  have f := sub_pos.mpr v
  have w : ¬Repeats c (4*T/((1-r)^2*(τ/L^2))) (T*D*L) :=
    fun z ↦ a ⟨_,_,by positivity,one_le_mul_of_one_le_of_one_le h l,z⟩
  unfold Repeats at w
  push Not at w
  obtain ⟨ε,α,φ⟩ := w
  refine ⟨ε/(T*L),by positivity,?_⟩
  intro n S R i d g x q j A B C
  by_contra! J
  obtain ⟨z,_,U,G⟩ := j.marked s x b l A B u v C J t y h e m
  apply φ (i+1) (Nat.succ_pos _) z _ G
  refine U.trans_lt ((mul_le_mul_of_nonneg_left B t.le).trans_lt ?_)
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp q

public theorem Missing.annulus (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (l : 1 ≤ L) (u : 0 ≤ r) (v : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n S R d}, Contraction.First c R τ n S → R < δ →
      d ≤ L*R → R ≤ d*r →
      ∃ i < n, ∃ g, Stop c S n i d g ∧ d*r < ‖critical i c‖ ∧ ‖critical i c‖ < d := by
  obtain ⟨δ,q,y⟩ := a.peripheral s p b l u v
  refine ⟨δ,q,?_⟩
  intro n S R d h m o k
  have t := pos_of_mul_pos_left (h.pos.trans_le k) u
  have j := k.trans (mul_le_of_le_one_right t.le v.le)
  obtain ⟨i,g,f⟩ := stop h j
  have z := y h m f j o k
  refine ⟨i,lt_of_le_of_ne f.le ?_,g,f,z,f.position h j⟩
  rintro rfl
  have w := mem_ball_zero_iff.mp (h.wide.2.2.1 h.wide.2.1)
  rw [critical_eq] at z
  exact (k.trans_lt z).not_ge w.le

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
