module

public import MandelbrotArea.SurgeryLayerFloor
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
# A signed estimate for any collection of close centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Layer

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {I J : Finset (↑components)} {D d : ℝ}


@[expose] public def mass (n : ℕ) (J : Finset (↑components)) := ∑ G ∈ J, times n G

public structure Packet (c : ℂ) (H : ↑components) (I J : Finset (↑components)) (M : ℝ) :
    Prop where
  member : H ∈ J
  inside : J ⊆ I
  radius : ∀ G ∈ J, dist (central H).val (central G).val ≤
    Real.exp (-(2*M)) * dist c (central G).val

public lemma Packet.partition (v : Packet c H I J M) :
    I.erase H \ J.erase H = I \ J := by
  ext G
  by_cases y : G = H
  · subst G
    simp [v.member]
  simp [y]

public lemma Packet.sum (v : Packet c H I J M) (u : c ∉ attracting)
    (t : period H ≤ n) (m : 0 ≤ M) :
    Layer.sum c n H I + M * (mass n J - times n H) ≤
      total c n (dist c (central H).val) (I \ J) := by
  have w := Finset.erase_subset_erase H v.inside
  have y : ∑ G ∈ I \ J, term c n H G ≤ total c n (dist c (central H).val) (I \ J) :=
    Finset.sum_le_sum (fun G _ ↦ term_le u n H G)
  have z : ∑ G ∈ J.erase H, term c n H G ≤ -M * mass n (J.erase H) := by
    rw [mass,Finset.mul_sum]
    exact Finset.sum_le_sum fun G e ↦ close u t m (Finset.mem_erase.mp e).1.symm
      (v.radius G (Finset.mem_erase.mp e).2)
  have e : mass n J = times n H + mass n (J.erase H) :=
    (Finset.add_sum_erase J (times n) v.member).symm
  rw [Layer.sum,← Finset.sum_sdiff w,v.partition,e]
  linarith only [y,z]

public theorem Packet.spread (v : Packet c H (disk c n R) J M) (u : c ∉ attracting)
    (a : 1 ≤ C) (l : Low c C n) (t : period H ≤ n) (w : dist c (central H).val ≤ R)
    (m : 0 ≤ M) :
    M * (mass n J - times n H) ≤ 3 * times n H + Real.log C +
      loss c C n R (dist c (central H).val) +
        total c n (dist c (central H).val) (disk c n R \ J) := by
  linarith only [v.sum u t m,lower u a l t w]

end Layer

end
end MandelbrotArea.Periods.Surgery
