module

public import MandelbrotArea.SurgeryShellWeight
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
# A simpler annular count after deleting all sufficiently old exposed centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shell

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def unseen (c : ℂ) (n : ℕ) (d : ℝ) : Finset (↑components) :=
  (Circuit.near c n (2*d)).filter fun G ↦
    times n G < 10^70 ∨ Edge.radius G < (dist c (central G).val-d)*times n G

@[expose] public def reduced (c : ℂ) (n : ℕ) (C d : ℝ) :=
  1+Real.log (((n:ℝ)+1)^3*C)+∑ G ∈ unseen c n d, times n G

public theorem trim (s : c ∉ attracting) (l : 1 ≤ C) (m : Low c C n)
    (h : Cluster.Nearest c n H) (e : d = dist c (central H).val) :
    Prefix.burden c n C (2*d) ≤ 2*reduced c n C d := by
  let f := fun G : ↑components ↦ times n G < 10^70 ∨
    Edge.radius G < (dist c (central G).val-d)*times n G
  let J := (Circuit.near c n (2*d)).filter fun G ↦ ¬ f G
  have a (G : ↑components) (v : G ∈ J) : Eligible c n G d ∧ 10^70 ≤ times n G := by
    obtain ⟨v,k⟩ := Finset.mem_filter.mp v
    unfold f at k
    push Not at k
    exact ⟨⟨s,e ▸ h.2,(Circuit.mem_near.mp v).1,by linarith only [k.1],k.2⟩,k.1⟩
  have y := weight l m (I:=J) (fun G v ↦ (a G v).1)
    (show (0:ℝ) < 10^70 by norm_num) (fun G v ↦ (a G v).2)
  have j : Prefix.burden c n C (2*d) = reduced c n C d + ∑ G ∈ J, times n G := by
    rw [Prefix.burden,reduced,Strip.weight,unseen,add_assoc _ _ (∑ G ∈ J, times n G)]
    exact congrArg (fun x : ℝ ↦ 1+Real.log (((n:ℝ)+1)^3*C)+x)
      (Finset.sum_filter_add_sum_filter_not (Circuit.near c n (2*d)) f (times n)).symm
  linarith only [y,j,burden_one c n (2*d) l]

end Shell

end
end MandelbrotArea.Periods.Surgery
