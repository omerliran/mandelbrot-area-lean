module

public import MandelbrotArea.SurgeryEnergyCoordinates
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
# The energy contribution from a single center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Energy

open Visits Layer
open scoped Classical ComplexConjugate
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d α : ℝ}


@[expose] public def row (c : ℂ) (n : ℕ) (D α : ℝ) (J : Finset (↑components))
    (H : ↑components) :=
  ∑ G ∈ J, times n G * kernel α (coordinate c D H) (coordinate c D G)

@[expose] public def price (c : ℂ) (C : ℝ) (n : ℕ) (R D α : ℝ) (J : Finset (↑components))
    (H : ↑components) :=
  overhead c C n R (dist c (central H).val) J + surcharge n H J +
    ∑ G ∈ J.erase H, times n G * bias c D α G +
      times n H * kernel α (coordinate c D H) (coordinate c D H)

public lemma subset (b : D ≤ R) (v : J ⊆ Circuit.near c n D) : J ⊆ Layer.disk c n R := by
  intro G h
  obtain ⟨l,q⟩ := Circuit.mem_near.mp (v h)
  exact Circuit.mem_near.mpr ⟨l,by linarith only [q,b,dist_nonneg (x:=c) (y:=(central G).val)]⟩

public lemma response (s : c ∉ attracting) (a : 1 ≤ C) (m : Low c C n) (b : D ≤ R)
    (p : 0 < α) (q : α < 1) (v : J ⊆ Circuit.near c n D) (w : H ∈ J) :
    times n H * Real.log (dist c (central H).val * jac H) + row c n D α J H ≤
      Real.log C + price c C n R D α J H := by
  obtain ⟨t,h⟩ := Circuit.mem_near.mp (v w)
  have k := band s a m (subset b v) w t (h.trans b)
  have j : ∑ G ∈ J.erase H, (pairLog c n H G +
      times n G * kernel α (coordinate c D H) (coordinate c D G)) ≤
      ∑ G ∈ J.erase H, times n G * bias c D α G := by
    apply Finset.sum_le_sum
    intro G y
    obtain ⟨z,d⟩ := Finset.mem_erase.mp y
    exact compare s p q h (Circuit.mem_near.mp (v d)).2 z.symm n
  rw [Finset.sum_add_distrib] at j
  rw [row,← Finset.add_sum_erase J _ w,price]
  linarith only [k,j]

public lemma row_sum (c : ℂ) (n : ℕ) (D α : ℝ) (J : Finset (↑components)) :
    ∑ H ∈ J, times n H * row c n D α J H =
      totalKernel J (times n) (coordinate c D) α := by
  apply Finset.sum_congr rfl
  intro H _
  rw [row,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ (mul_assoc _ _ _).symm)

end Energy

end
end MandelbrotArea.Periods.Surgery
