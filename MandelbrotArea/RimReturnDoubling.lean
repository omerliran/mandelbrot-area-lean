module

public import MandelbrotArea.RimReturnGrowth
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
# Doubling the stopping depth inside any fixed radial band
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

/-- Moving inwards through any fixed ratio forces more than
a doubling of the stopping depth, at all sufficiently small scales. -/
public theorem Missing.double (h : Missing c) (s : InfiniteReturns c)
    (p : 0 < τ) (b : τ ≤ 1/8) (o : 1 < A) (u : A < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R S n i j g f}, Contraction.First c R τ n S → R < δ →
      Stop c S n i (B*R) g → Stop c S n j (A*R) f → 2*i < j := by
  obtain ⟨C,v,y⟩ := exists_between u
  obtain ⟨D,w,Y⟩ := exists_between y
  obtain ⟨E,z,V⟩ := exists_between Y
  let T := 16*E^2*(10*E^2/((1-1/A)^2*τ))
  have A₁ := zero_lt_one.trans o
  have C₁ := A₁.trans v
  have D₁ := C₁.trans w
  have E₁ := D₁.trans z
  have B₁ := E₁.trans V
  have W := mul_pos (sub_pos.mpr v) (sub_pos.mpr z)
  let K := max 2 (T / ((C-A)*(E-D)) + 1)

  have k : 2 ≤ K := le_max_left _ _
  have U : T < K*(C-A)*(E-D) := by
    rw [mul_assoc,← div_lt_iff₀ W]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨δ,r,H⟩ := h.steep (show 0 ≤ E/B by positivity) ((div_lt_one B₁).mpr V)
    (show 0 < K by linarith only [k]) B₁
  obtain ⟨η,t,J⟩ := h.peripheral s p b (o.trans (v.trans w)).le
    (show 0 ≤ C/D by positivity) ((div_lt_one D₁).mpr w)
  refine ⟨min δ η,lt_min r t,?_⟩
  intro R S n i j g f a d x y
  have m := a.pos
  have e : R ≤ A*R := le_mul_of_one_le_left m.le o.le
  have q : R ≤ C*R := e.trans (mul_le_mul_of_nonneg_right v.le m.le)
  have v₀ := q.trans (mul_le_mul_of_nonneg_right w.le m.le)
  have v₁ := v₀.trans (mul_le_mul_of_nonneg_right z.le m.le)
  have v₂ := v₁.trans (mul_le_mul_of_nonneg_right V.le m.le)
  have e₀ : B*R*(E/B) = E*R := by field_simp
  have e₁ : D*R*(C/D) = C*R := by field_simp
  obtain ⟨l,F,G⟩ := stop a v₀
  have d₀ := J a (lt_min_iff.mp d).2 G v₀ le_rfl (e₁.symm ▸ q)
  rw [e₁] at d₀
  by_contra! j₀
  have d₁ : Steep c S n (A*R) (B*R*(E/B)) K := H a (lt_min_iff.mp d).1 x v₂ (e₀.symm ▸ v₁) le_rfl y e j₀
  rw [e₀] at d₁
  exact U.not_ge (d₁.bound s a b k o v w z G d₀)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
