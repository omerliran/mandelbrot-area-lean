module

public import MandelbrotArea.SurgeryRayProductWeight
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
# Superquadratic growth near old nearest centers if coverage fails
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


public theorem coverage (s : c ∉ attracting) (p : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ∃ (H : ↑components) (L : ℝ), Cluster.Nearest c n H ∧
      10^34 ≤ times n H ∧ 1 ≤ L ∧ Real.log (times n H) ≤ L ∧
      base (4*period H) ≤ L * times n H ∧ loadAt c H n L ≤ B * (times n H)^2) :
    Ample c := by
  apply Parabola.coverage s (constant_pos (by linarith only [p] : 1 ≤ 8*B))
  refine h.mono ?_
  rintro n ⟨H,L,e,k,a,l,b,j⟩
  exact ⟨H,e,square_contact s e k p a l b j⟩

public theorem obstruction (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ (H : ↑components) (L : ℝ), Cluster.Nearest c n H →
      10^34 ≤ times n H → 1 ≤ L → Real.log (times n H) ≤ L →
      base (4*period H) ≤ L * times n H → B * (times n H)^2 < loadAt c H n L := by
  by_contra! h
  exact f (coverage s p h)

@[expose] public def width (n : ℕ) (H : ↑components) :=
  max (max 1 (Real.log (times n H))) (base (4*period H) / times n H)

public theorem many (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10^34 ≤ times n H →
      B * (times n H)^2 < ∑ G ∈ neighborhood c H (width n H), times n G := by
  filter_upwards [obstruction s p f] with n u H h k
  refine (u H (width n H) h k ?_ ?_ ?_).trans_le (count_le h k _)
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  exact (div_le_iff₀ (one_pos.trans_le (times_one h.1))).mp (le_max_right _ _)

public theorem growing (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H → 10^34 ≤ times n H →
      B * times n H < weight c H (width n H) := by
  filter_upwards [Parabola.obstruction s (constant_pos p) f] with n u H h k
  by_contra! j
  apply (u H h).not_ge
  exact contact s h k p ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_left _ _))
    ((div_le_iff₀ (one_pos.trans_le (times_one h.1))).mp (le_max_right _ _)) j

end RayProduct

end
end MandelbrotArea.Periods.Surgery
