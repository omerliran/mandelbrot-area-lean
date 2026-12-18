module

public import MandelbrotArea.SurgeryParabolaHalf
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Linear depth control at the endpoint of a parabolic widening profile
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Parabola

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
open Cone

variable {H G : ↑components} {T D d α β u : ℝ}


namespace Profile

variable (P₀ : Profile H z t)
include P₀

public lemma chains (p : 0 < u) (b : u ≤ 1) (l : Edge.radius H ≤ 16*(t*u^3))
    (e : 16*(t*u^3) ≤ n*Edge.radius H) : Edge.radius H ≤ 48*value H z t u := by
  have r := Edge.pos H
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero] at e
    linarith only [r,l,e]
  | succ n ih =>
    rw [Nat.cast_succ] at e
    rcases le_or_gt (t*u^3) (Edge.radius H/2) with k|k
    · exact P₀.base p l k
    have h := ih (half_pos p) (by linarith only [b])
      (by linarith only [k]) (by linarith only [k,r,e])
    exact h.trans (mul_le_mul_of_nonneg_left (P₀.half p b) (by norm_num))

public theorem depth : Edge.radius H ≤ 1200*t*Tangent.depth H (along H z t) := by
  have p := Edge.pos H
  obtain ⟨n,h⟩ := exists_nat_gt (16*t / Edge.radius H)
  have y := P₀.chains one_pos le_rfl (by
    simp only [one_pow,mul_one]
    linarith only [P₀.large,P₀.pos])
    (n:=n) (by simpa using ((div_lt_iff₀ p).mp h).le)
  rw [value,level,one_pow,mul_one] at y
  linarith only [y]

end Profile

end Parabola

end
end MandelbrotArea.Periods.Surgery
