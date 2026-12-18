module

public import MandelbrotArea.SurgeryPressureAbsorb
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
# A local concentration criterion for actual nearest centers at arbitrary cutoffs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


public theorem coverage (s : c ∉ attracting) (p : 1 ≤ B)
    (w : ∃ᶠ n in atTop, ∃ (H : ↑components) (R T t : ℝ), TwoScale.Path c n H R T ∧
      offset H ≤ t ∧ t ≤ reach n H ∧ 2*t ≤ dist c (central H).val ∧
      T^3*burden c n 1 R*t ≤ B*reach n H*(strength c n H R t + times n H)) :
    Ample c := by
  have a := one_pos.trans_le p
  have v := Real.log_pos (show 1 < 4*10^30*B by linarith only [p])
  apply Parabola.coverage s (show 0 < 2*10^10*B*Real.log (4*10^30*B) by positivity)
  refine w.mono ?_
  rintro n ⟨H,R,T,t,u,l,m,q,b⟩
  obtain ⟨x,h⟩ := test u l m q
  exact ⟨H,u.nearest,h.contact p b⟩

public theorem obstruction (s : c ∉ attracting) (p : 1 ≤ B) (f : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ (H : ↑components) (R T t : ℝ), TwoScale.Path c n H R T →
      offset H ≤ t → t ≤ reach n H → 2*t ≤ dist c (central H).val →
      B*reach n H*(strength c n H R t + times n H) < T^3*burden c n 1 R*t := by
  by_contra! h
  exact f (coverage s p h)

public theorem disk_coverage (s : c ∉ attracting) (p : 1 ≤ B)
    (w : ∃ᶠ n in atTop, ∃ (H : ↑components) (R T t : ℝ), TwoScale.Path c n H R T ∧
      offset H ≤ t ∧ t ≤ reach n H ∧ 2*t ≤ dist c (central H).val ∧
      t + dist c (central H).val ≤ R ∧ T^3*burden c n 1 R*t ≤
      B*reach n H*Strip.weight (central H).val (complete n H) t) : Ample c := by
  apply coverage s (show 1 ≤ 4*B by linarith only [p])
  refine w.mono ?_
  rintro n ⟨H,R,T,t,u,l,m,q,g,b⟩
  obtain ⟨x,h⟩ := test u l m q
  refine ⟨H,R,T,t,u,l,m,q,?_⟩
  have a := one_pos.trans_le p
  linarith only [b,mul_le_mul_of_nonneg_left (h.disk_sum g) (mul_nonneg a.le u.positive.le)]

end Pressure

end
end MandelbrotArea.Periods.Surgery
