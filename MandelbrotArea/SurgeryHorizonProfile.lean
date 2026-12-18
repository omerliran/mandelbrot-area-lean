module

public import MandelbrotArea.SurgeryHorizonGeometry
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
# A nearest-center test with logarithmic weights and no exterior hypotheses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}
open Crowd
variable {H : ↑components} {D : ℝ}

@[expose] public def width (C : ℝ) (n : ℕ) (H : ↑components) :=
  max (1+Real.log (period H)) (Crowd.width C n H)

public lemma wide (C : ℝ) (n : ℕ) (H : ↑components) :
    4 ≤ width C n H := (Crowd.width_four _ _ _).trans (le_max_right _ _)

@[expose] public def radius (c : ℂ) (C : ℝ) (n : ℕ) (H : ↑components) :=
  width C n H * dist c (central H).val

public structure Profile (c : ℂ) (C A : ℝ) (n : ℕ) (H : ↑components) : Prop where
  nearest : Cluster.Nearest c n H
  charge : total c n (dist c (central H).val)
    (Circuit.near c n (2*radius c C n H)) ≤ A*times n H
  periods : ∀ V : ↑components, dist c (central V).val ≤ 200000001*radius c C n H →
    period H ≤ A*(period V:ℝ)

public lemma periods (h : period H ≤ n) (d : period H ≤ A*(period G:ℝ)) :
    times n G ≤ 2*A*times n H := by
  apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
  linarith only [Approach.period_upper n G,Approach.period_lower h,
    mul_le_mul_of_nonneg_left d (times_nonneg n H)]

public lemma in_disk (u : c ∉ attracting) (C : ℝ) (n : ℕ) (H : ↑components) :
    dist c (central H).val ≤ 200000001*radius c C n H := by
  unfold radius
  have p := center_dist_pos u H
  linarith only [p,mul_le_mul_of_nonneg_right (wide C n H) p.le]

public lemma Profile.local_test (d : Profile c C A n H) (u : c ∉ attracting) (b : 1 ≤ A) :
    Local c n (dist c (central H).val) (width C n H) (2*A*times n H) := by
  have y := d.nearest.1
  have t := times_one y
  have k := one_le_mul_of_one_le_of_one_le b t
  refine ⟨center_dist_pos u _,by linarith only [k],wide _ _ _,
    d.charge.trans (by linarith only [k]),?_⟩
  obtain ⟨F,v⟩ := first ⟨period H,H,rfl,in_disk u C n H⟩
  have e := v.earliest H (in_disk u C n H)
  refine ⟨F,v,e.trans y,?_⟩
  apply mul_le_mul _ (Horizon.periods y (d.periods F v.near)) (times_nonneg _ _)
    (le_trans (by norm_num) (wide _ _ _))
  have p : (0:ℝ) < period F := by exact_mod_cast period_pos F
  exact (add_le_add_right (Real.log_le_log p (by exact_mod_cast e)) _).trans (le_max_left _ _)

end Horizon

end
end MandelbrotArea.Periods.Surgery
