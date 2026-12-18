module

public import MandelbrotArea.FullPullMargin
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
# The condition at any fixed margin and the coverage obstruction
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

/-- The multiplicative separation and the derivative bound are fixed, while
the depth can vary. -/
@[expose] public def Repeats (c : ℂ) (A B : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < δ ∧ Slow c z n A B

@[expose] public def Missing (c : ℂ) :=
  ¬ ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ Repeats c A B

public theorem Missing.sparse (h : Missing c) (s : InfiniteReturns c) : Sparse c := by
  apply Landing.sparse s
  rintro ⟨A,p,u⟩
  exact h ⟨A,12,p,by norm_num,u⟩

public lemma constants (t : 0 ≤ r) (u : r < 1) :
    ∃ T D : ℝ, 0 < T ∧ 0 ≤ D ∧ 1 ≤ T*D ∧
      36*(1+stretch r) ≤ 25*T^2 ∧ stretch r ≤ D^2 := by
  let d := (1+r)/(1-r)
  have a : 1 ≤ d := (le_div_iff₀ (sub_pos.mpr u)).mpr (by linarith)
  have b : 0 < d := zero_lt_one.trans_le a
  have l : 1 ≤ d^2 := one_le_pow₀ a
  refine ⟨2*d,d,by positivity,b.le,?_,?_,le_rfl⟩
  · linarith only [l]
  change 36*(1+d^2) ≤ _
  linarith only [l]

public theorem margins (s : InfiniteReturns c)
    (v : 0 < τ) (t : 0 ≤ r) (u : r < 1)
    (h : ∀ δ : ℝ, 0 < δ → ∃ R n b, R < δ ∧ τ ≤ b ∧ b ≤ 1/8 ∧ Room c n R b r) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ Repeats c A B := by
  obtain ⟨T,D,p,d,k,m,a⟩ := constants t u
  have e := sub_pos.mpr u
  refine ⟨4*T/((1-r)^2*τ),T*D,by positivity,k,?_⟩
  intro δ l
  obtain ⟨R,n,b,q,j,i,z⟩ := h (δ/T) (by positivity)
  obtain ⟨w,o,x,y,f⟩ := z.preimage s i t u p.le d k m a
  refine ⟨n+1,Nat.succ_pos _,w,o.trans_lt ?_,x,y,f.trans ?_⟩
  · rw [mul_comm];exact (lt_div_iff₀ p).mp q
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left j (sq_nonneg _))

public theorem Missing.loss (a : Missing c) (s : InfiniteReturns c)
    (v : 0 < τ) (t : 0 ≤ r) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n b}, R < δ → τ ≤ b → b ≤ 1/8 → ¬Room c n R b r := by
  by_contra! h
  exact a (margins s v t u (by simpa only [and_assoc] using h))

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
