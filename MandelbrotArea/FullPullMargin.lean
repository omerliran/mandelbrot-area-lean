module

public import MandelbrotArea.FullPullOrbit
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
# A sufficient condition using only a margin for the first large image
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

/-- A first pullback with the specified space left in the target. -/
@[expose] public def Room (c : ℂ) (n : ℕ) (R τ r : ℝ) :=
  ∃ S, Contraction.First c R τ n S ∧ ∀ x ∈ S, ‖(quad c)^[n] x‖ ≤ r*R

public theorem Room.preimage (h : Room c n R τ r) (s : InfiniteReturns c)
    (b : τ ≤ 1/8) (l : 0 ≤ r) (u : r < 1)
    (t : 0 ≤ T) (d : 0 ≤ D) (k : 1 ≤ T*D)
    (m : 36*(1+stretch r) ≤ 25*T^2) (v : stretch r ≤ D^2) :
    ∃ z, ‖z‖ ≤ T*R ∧ Slow c z (n+1) (4*T/((1-r)^2*τ)) (T*D) := by
  obtain ⟨S,a,w⟩ := h
  obtain ⟨g,o⟩ := interior a b l u w
  obtain ⟨z,e⟩ := Ramified.root c (g 0)
  have y := o.size s e t m
  obtain ⟨x,j,q⟩ := a.wide.2.2.2
  refine ⟨z,y,?_,?_,o.derivative ⟨x,j,q.le⟩ a.rate e y⟩
  · rw [iterate_succ_apply,e,o.chart.solves _ Charts.center_mem,o.chart.base]
  rintro (_|i) f
  · rw [iterate_zero_apply]
    exact le_mul_of_one_le_left (norm_nonneg _) k
  rw [iterate_succ_apply,e,mul_assoc T]
  refine y.trans (mul_le_mul_of_nonneg_left ?_ t)
  apply le_of_sq_le_sq _ (mul_nonneg d (norm_nonneg _))
  rw [mul_pow]
  exact (o.guarded a (by omega : i < n)).trans
    (mul_le_mul_of_nonneg_right v (sq_nonneg _))

public theorem Room.half (h : Room c n R τ (1/2)) (s : InfiniteReturns c)
    (b : τ ≤ 1/8) :
    ∃ z, ‖z‖ ≤ 4*R ∧ Slow c z (n+1) (64/τ) 12 := by
  have u : stretch (1/2) = 9 := by unfold stretch;norm_num
  have e := h.preimage (T:=4) (D:=3) s b (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [u];norm_num) (by rw [u];norm_num)
  rwa [show 4*(4:ℝ)/((1-1/2)^2*τ) = 64/τ by ring,
    show (4:ℝ)*3=12 by norm_num] at e

public theorem enough (s : InfiniteReturns c) (b : τ ≤ 1/8)
    (k : ∀ δ : ℝ, 0 < δ → ∃ n R, R < δ ∧ Room c n R τ (1/2)) :
    Supply c (64/τ) := by
  intro δ l
  obtain ⟨n,R,p,h⟩ := k (δ/4) (by positivity)
  obtain ⟨z,m,v⟩ := h.half s b
  exact ⟨n+1,Nat.succ_pos _,z,by linarith only [m,p],v⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
