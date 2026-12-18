module

public import MandelbrotArea.CenterGains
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
# Coverage at large enough changes of the nearest-center distance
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

open Carve
variable {κ β : ℝ}

/-- A list with unbounded indices is sufficient. -/
public theorem gained (p : 0 < L) (v : 0 < A) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {c : ℂ} {κ β : ℝ}, c ∉ attracting →
      (∃ᶠ n : ℕ in atTop, Sample c n κ β L ∧ ‖dyn c (n+1)‖ ≤ A ∧
        D ≤ gain c n * Carve.mass c n κ β ^ 5) → Ample c := by
  obtain ⟨D,T,d,t,h⟩ := sample_gap p v
  refine ⟨D,d,?_⟩
  intro c κ β o w
  apply infinite_scores (show 0 < T^2 by positivity)
  intro k
  have m := (k.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨s,u,e⟩,y⟩ := (w.and_eventually m).exists
  have z : 0 < gain c n :=
    pos_of_mul_pos_left ((one_pos.trans_le d).trans_le e) (pow_pos s.positive 5).le
  obtain ⟨j,l⟩ := gap_at_gain o z
  have a := h o s u j l e
  have x := y (closest c n) (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) a 2)
  omega

/-- If coverage fails, even the ratios of successive nearest-center distances
are controlled on the selected returns, unless the derivative becomes small. -/
public theorem sample_alternative :
    ∃ κ β L A D : ℝ, 0 < κ ∧ 0 < β ∧ 0 < L ∧ 0 < A ∧ 1 ≤ D ∧
    ∀ c, InfiniteReturns c →
      (∀ δ : ℝ, 0 < δ → ∃ᶠ i : ℕ in atTop,
        ‖critical i c‖ < δ ∧ Sample c i κ β L ∧ ‖dyn c (i+1)‖ ≤ A) ∧
      (Ample c ∨ ∀ᶠ i : ℕ in atTop, Sample c i κ β L → ‖dyn c (i+1)‖ ≤ A →
        proximity c (i-1) * Carve.mass c i κ β ^ 5 < (D+1) * proximity c i) := by
  obtain ⟨κ,β,L,ε,A,t,b,l,e,p,h⟩ := samples
  obtain ⟨D,y,f⟩ := gained l p
  refine ⟨κ,β,L,A,D,t,b,l,p,y,fun c s ↦ ⟨?_,or_iff_not_imp_left.mpr ?_⟩⟩
  · exact fun δ a ↦ (h c s δ a).mono fun i ⟨d,m,_,j⟩ ↦ ⟨d,m,j.forward e⟩
  intro o
  by_contra! k
  apply o
  apply f (κ:=κ) (β:=β) s.exceptional_mem.2
  apply k.mono
  rintro i ⟨u,z,r⟩
  refine ⟨u,z,?_⟩
  have a := proximity_pos s.exceptional_mem.2 i
  rw [gain,sub_mul,div_mul_eq_mul_div,le_sub_iff_add_le,le_div_iff₀ a]
  linarith only [r,mul_le_mul_of_nonneg_right (pow_le_one₀ u.positive.le u.one (n:=5)) a.le]

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
