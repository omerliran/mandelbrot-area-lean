module

public import MandelbrotArea.CuspSeparation
public import MandelbrotArea.BranchPosition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A nonvanishing analytic function with a quantitative floor at nearby roots
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages Carve.Clearance

@[expose] public def gauge (c x y : ℂ) (n : ℕ) :=
  (x-y) * mulAt c x n ^ 2

public lemma gauge_norm (c x y : ℂ) (n : ℕ) :
    ‖gauge c x y n‖ = dist x y * ‖mulAt c x n‖^2 := by
  rw [gauge,norm_mul,norm_pow,dist_eq_norm]

public lemma gauge_analytic (f : Pull a R n g) (w : Pull a R i Y) :
    AnalyticOnNhd ℂ (fun z ↦ gauge z (g z) (Y z) n) (ball a R) := by
  intro z t
  have d : AnalyticAt ℂ (fun v ↦ mulAt v (g v) n) z :=
    (NeutralCycle.an_weight n _).comp (analyticAt_id.prod (f.ana z t))
  exact ((f.ana z t).sub (w.ana z t)).mul (d.pow 2)

public theorem Near.between (b : Near c x n B) (p : 0 < ε) (m : ε ≤ 1/2)
    (u : Outside c n ε) (d : ∀ i < n, critical i c ≠ 0) (e : (quad c)^[n] x = 0)
    (y₀ : ∃ z, Earlier c n z)
    (v : Earlier c n y ∨ ((quad c)^[n] y = 0 ∧ x ≠ y)) : ε ≤ 10^120 * B * ‖gauge c x y n‖ := by
  obtain ⟨_,v₀⟩ := y₀
  obtain ⟨z,h,k,t⟩ := closest d v₀
  let R := Real.sqrt (ε * dist c z / 10^120)
  have r : 0 < R := by unfold R; positivity
  have a : 10^120 * R^2 = ε * dist c z := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    ring
  have s : Carve.Clearance.Scale c n R (dist c z) ε := ⟨r,k,m,a.le,t⟩
  have w := (s.separate u e h).trans (mul_le_mul_of_nonneg_left (b z h) (norm_nonneg _))
  have q := mul_le_mul w (s.separates u e v) (by positivity)
    ((show 0 ≤ 128*R by positivity).trans w)
  rw [gauge_norm]
  apply le_of_mul_le_mul_right _ k
  linarith only [q,a,sq_nonneg R]

public theorem Near.floor (b : Near c x n B) (p : 0 < ε) (m : ε ≤ 1/2)
    (u : Outside c n ε) (d : ∀ i < n, critical i c ≠ 0) (e : (quad c)^[n] x = 0)
    (v : Earlier c n y) : ε ≤ 10^120 * B * ‖gauge c x y n‖ :=
  b.between p m u d e ⟨_,v⟩ (.inl v)

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
