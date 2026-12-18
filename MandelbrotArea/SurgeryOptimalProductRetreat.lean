module

public import MandelbrotArea.SurgeryOptimalProductObstruction
public import MandelbrotArea.RimReturnGapSubperiodShort
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Shortening the second index at a fixed gain
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace OptimalProduct

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath

public theorem retreat (p : 0 < δ) (b : 1 ≤ B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n, Gap.Shielded c j B →
        ∃ r ≤ j, q*(r+1) ≤ n+1 ∧ ‖critical r c‖ ≤ C*‖critical j c‖ := by
  obtain ⟨C,_,v,_,F⟩ := Gap.Subperiod.short q b p u
  refine ⟨C,v,?_⟩
  intro c s f
  obtain ⟨N,H⟩ := eventually_atTop.mp (F s f)
  filter_upwards [eventually_ge_atTop (q*(N+1))] with n l
  intro g j k e
  by_cases t : q*(j+1) ≤ n+1
  · exact ⟨j,le_rfl,t,le_mul_of_one_le_left (norm_nonneg _) v⟩
  have y : N+1 < j+1 := Nat.lt_of_mul_lt_mul_left (l.trans_lt (by omega : n < q*(j+1)))
  have z : n ≤ q*(j+1)-1 := by omega
  have h : (1+δ)*proximity c n ≤ proximity c (n-1) := by
    rw [add_comm]
    exact (le_div_iff₀ (proximity_pos s n)).mp (le_sub_iff_add_le.mp g)
  have J := (mul_le_mul_of_nonneg_left (proximity_mono c z)
    (show 0 ≤ 1+δ by positivity)).trans (h.trans (proximity_mono c (Nat.sub_le_sub_right k 1)))
  obtain ⟨r,v,t,x,_⟩ := H j (by omega) e J
  exact ⟨r,t.le,by omega,x⟩

end OptimalProduct

end
end MandelbrotArea.Periods.Surgery
