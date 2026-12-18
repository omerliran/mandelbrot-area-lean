module

public import MandelbrotArea.SurgeryPrefixEstimate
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
# A quadratic count condition supported on the nearest annulus alone
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Prefix

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def burden (c : ℂ) (n : ℕ) (C R : ℝ) :=
  1+Real.log (((n:ℝ)+1)^3*C)+Strip.weight c n R

public theorem estimate (s : c ∉ attracting) (l : 1 ≤ C) (m : Low c C n)
    (h : Cluster.Nearest c n H) (k : 10^34 ≤ times n H)
    (p : 0 < R) (a : 1 ≤ T) (v : R ≤ 2*dist c (central H).val)
    (w : R ≤ T*(R-dist c (central H).val)) :
    times n H * (dist c (central H).val * jac H) ≤ 10^40*T^3*burden c n C R := by
  have j := (sub_pos.mp (pos_of_mul_pos_right (p.trans_le w) (zero_le_one.trans a))).le
  have u : Data c n H C R T (Strip.weight c n R) :=
    ⟨Strip.local_data s h j,l,m,h.1,a,w⟩
  obtain ⟨x,f⟩ := nearest s h k
  rw [burden]
  linarith only [u.estimate f (by linarith only [k]),cost_le s h l a v j]

public theorem coverage (s : c ∉ attracting) (l : 1 ≤ C) (b : 0 < B)
    (f : ∃ᶠ n in atTop, Low c C n ∧ ∃ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H ∧
      10^34 ≤ times n H ∧ 0 < R ∧ 1 ≤ T ∧ R ≤ 2*dist c (central H).val ∧
      R ≤ T*(R-dist c (central H).val) ∧ T^3*burden c n C R ≤ B*(times n H)^2) :
    Ample c := by
  apply Parabola.coverage s (show 0 < 10^40*B by positivity)
  refine f.mono ?_
  rintro n ⟨m,H,R,T,h,k,p,a,v,w,u⟩
  refine ⟨H,h,?_⟩
  apply le_of_mul_le_mul_left _ (one_pos.trans_le (times_one h.1))
  linarith only [u,estimate s l m h k p a v w]

public theorem obstruction (s : c ∉ attracting) (l : 1 ≤ C) (f : ¬Ample c) (b : 0 < B) :
    ∀ᶠ n in atTop, Low c C n → ∀ (H : ↑components) (R T : ℝ), Cluster.Nearest c n H →
      10^34 ≤ times n H → 0 < R → 1 ≤ T → R ≤ 2*dist c (central H).val →
      R ≤ T*(R-dist c (central H).val) → B*(times n H)^2 < T^3*burden c n C R := by
  by_contra! h
  exact f (coverage s l b h)

public theorem many (s : c ∉ attracting) (l : 1 ≤ C) (f : ¬Ample c) (b : 0 < B)
    (a : 1 ≤ T) :
    ∀ᶠ n in atTop, Low c C n → ∀ (H : ↑components) (R : ℝ), Cluster.Nearest c n H →
      10^34 ≤ times n H → 0 < R → R ≤ 2*dist c (central H).val →
      R ≤ T*(R-dist c (central H).val) → 1+Real.log (((n:ℝ)+1)^3*C) ≤ B*(times n H)^2 →
      B*(times n H)^2 < Strip.weight c n R := by
  have p := one_pos.trans_le a
  filter_upwards [obstruction s l f (show 0 < 2*T^3*B by positivity)]
    with n u m H R h k q v w j
  have r := u m H R T h k q a v w
  rw [burden] at r
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T^3 by positivity)
  linarith only [r,mul_le_mul_of_nonneg_left j (show 0 ≤ T^3 by positivity)]

end Prefix

end
end MandelbrotArea.Periods.Surgery
