module

public import MandelbrotArea.SurgeryCircuitProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Derivative drop with low sublevel degree forces actual parameter coverage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

public theorem radial_contact_budget (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n) (b : 1 ≤ B)
    (bk : 1 ≤ P) (e : budget n B ≤ (170 + Real.log (2*P)) * Real.sqrt (n+1))
    (u : mass n (Barrier.roots c n B) ≤ m)
    (w : (12*scale m n)^m * ‖dyn c n‖ < B) :
    dist c (central H).val * jac H ≤ cap P C m := by
  have d := radial_disk s h (scale_one m n) u w
  apply disk_contact_budget s h a l b bk e (fun _ z ↦ (Sublevel.piece_lt (d z)).le)
  have y : near c n (scale m n * dist c (central H).val) ⊆ Barrier.roots c n B := by
    intro V k
    obtain ⟨t,x⟩ := mem_near.mp k
    apply Barrier.mem_roots.mpr
    exact ⟨t,d (by rwa [mem_closedBall,dist_comm])⟩
  exact (Finset.sum_le_sum_of_subset y).trans u

public theorem radial_contact (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n) (b : 1 ≤ B)
    (u : mass n (Barrier.roots c n B) ≤ m)
    (w : (12*scale m n)^m * ‖dyn c n‖ < B) :
    dist c (central H).val * jac H ≤ cap B C m :=
  radial_contact_budget s h a l b b (budget_le b n) u w

public theorem radial_chart (s : c ∉ attracting) (h : Nearest c n H)
    (a : 1 ≤ C) (l : Low c C n) (b : 1 ≤ B)
    (u : mass n (Barrier.roots c n B) ≤ m)
    (w : (12*scale m n)^m * ‖dyn c n‖ < B) :
    Distortion.Chart c H (1/(4*cap B C m)) (16*π) :=
  chart_at_center s (cap_pos a B m) (radial_contact s h a l b u w)

public theorem radial_coverage (s : c ∉ attracting) (a : 1 ≤ C) (b : 1 ≤ B)
    (v : ∃ᶠ n in atTop, Low c C n ∧ mass n (Barrier.roots c n B) ≤ m ∧
      (12*scale m n)^m * ‖dyn c n‖ < B) :
    Ample c := by
  apply nearest_coverage s (cap_pos a B m)
  apply (v.and_eventually (nearest_eventually c)).mono
  rintro n ⟨⟨l,u,w⟩,H,h⟩
  exact ⟨H,h,radial_contact s h a l b u w⟩

public theorem radial_obstruction (s : c ∉ attracting) (f : ¬Ample c)
    (a : 1 ≤ C) (b : 1 ≤ B) (m : ℕ) :
    ∀ᶠ n in atTop, Low c C n → mass n (Barrier.roots c n B) ≤ m →
      B ≤ (12*scale m n)^m * ‖dyn c n‖ := by
  by_contra! y
  exact f (radial_coverage s a b y)

end Circuit

end
end MandelbrotArea.Periods.Surgery
