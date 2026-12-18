module

public import MandelbrotArea.SurgeryParabolaNearest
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
# Coverage with a full multiplicity allowance in the center Jacobian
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


public theorem ratio (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (t : dist c (central H).val * jac H ≤ B * Crowd.times n H) :
    (dist c (central H).val)^2 * π ≤ 32*10^40*B^2 * volume.real H.val := by
  have d := center_dist_pos s H
  have p := Edge.pos H
  have a : dist c (central H).val ≤ 4*B*(Crowd.times n H * Edge.radius H) := by
    linarith only [mul_le_mul_of_nonneg_right (Edge.scales H).1 d.le,
      mul_le_mul_of_nonneg_right t p.le]
  have l := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le a 2) Real.pi_pos.le
  linarith only [l,mul_le_mul_of_nonneg_left (nearest_area s h) (sq_nonneg B)]

public lemma ample (p : 0 < B) (w : Set.Infinite
    {G : ↑components | (dist c (central G).val)^2 * π ≤ B * volume.real G.val}) : Ample c := by
  let e := w.natEmbedding _
  let F : ℕ → ↑components := fun i ↦ (e i).val
  have t : Injective F := Subtype.val_injective.comp e.injective
  refine ⟨B,p,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n y
  refine ⟨(Finset.range n).image F,?_,?_⟩
  · rw [Finset.card_image_of_injective _ t,Finset.card_range]
  intro G h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  have l : (dist c (central (F j)).val)^2 * π ≤ B * volume.real (F j).val := (e j).property
  exact l.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right p.le
    (by exact_mod_cast y : 1 ≤ (n:ℝ))) measureReal_nonneg)

public theorem coverage (s : c ∉ attracting) (p : 0 < B)
    (h : ∃ᶠ n in atTop, ∃ H : ↑components, Cluster.Nearest c n H ∧
      dist c (central H).val * jac H ≤ B * Crowd.times n H) : Ample c := by
  apply ample (show 0 < 32*10^40*B^2 by positivity)
  intro t
  have w := (t.eventually_all (p:=fun H n ↦ ¬Cluster.Nearest c n H)).mpr
    (fun H _ ↦ Cluster.no_fixed s H)
  obtain ⟨n,⟨H,l,y⟩,u⟩ := (h.and_eventually w).exists
  exact u H (ratio s l y) l

public theorem obstruction (s : c ∉ attracting) (p : 0 < B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ H : ↑components, Cluster.Nearest c n H →
      B * Crowd.times n H < dist c (central H).val * jac H := by
  by_contra! h
  exact f (coverage s p h)

end Parabola

end
end MandelbrotArea.Periods.Surgery
