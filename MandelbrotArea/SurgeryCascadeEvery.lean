module

public import MandelbrotArea.SurgeryCascadeContact
public import MandelbrotArea.DoubleCoverage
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
# A second period after any large gain before a derivative record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cascade

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open Ramified.Landing.FullPull


open Contacts

public theorem every (s : c ∈ exceptional) (w : ¬Ample c) (a : 1 ≤ A) (e : 0 < δ) :
    ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ m, Low c A (n+1+m) →
      ∃ G : ↑components, n+1 < period G ∧ period G ≤ min (n+1+m) (2*(n+1)) ∧
        dist c (central G).val < (1+δ)*proximity c n := by
  obtain ⟨N,t⟩ := eventually_atTop.1 (Double.neighbors s.2 w e)
  filter_upwards [contact s w a e,eventually_ge_atTop (N+1)] with n u l
  intro v m b
  rcases le_or_gt m n with k|k
  · obtain ⟨G,f,h,j⟩ := u v m k b
    exact ⟨G,f,by omega,j⟩
  let H := closest c n
  have p : period H = n+1 := (gap_at_gain s.2 (e.trans_le v)).1
  obtain ⟨G,i,d⟩ := t (n+1) (by omega) H (closest_spec c n)
  have h : dist c (central G).val < (1+δ)*proximity c n := by
    unfold proximity
    change dist c (central G).val < (1+δ)*dist c (central H).val
    linarith only [d,dist_triangle_right c (central G).val (central H).val]
  have y : (1+δ)*proximity c n ≤ proximity c (n-1) := by
    rw [Contacts.gain,le_sub_iff_add_le,le_div_iff₀ (proximity_pos s.2 n),add_comm] at v
    exact v
  rcases i with i|i
  · exact False.elim (h.not_ge (y.trans ((closest_spec c (n-1)).2 G (by omega))))
  exact ⟨G,by omega,by omega,h⟩

end Cascade

end
end MandelbrotArea.Periods.Surgery
