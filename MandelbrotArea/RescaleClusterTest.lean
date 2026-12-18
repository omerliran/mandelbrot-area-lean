module

public import MandelbrotArea.RescaleClusterSurround
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Coverage if the earlier centers do not link a nearest center to twice its distance
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

@[expose] public def Diameter (c a : ℂ) (n : ℕ) (ε : ℝ) :=
  Crosses (prior n) a 0 (2*proximity c n) (ε * proximity c n)

public theorem nearest (s : c ∈ exceptional) (f : ¬Ample c) (v : c ∈ closure centers)
    (b : 1 ≤ B) (q : 0 < ε) (t : ε ≤ 1) :
    ∀ᶠ n in atTop, Shielded c n B → ∀ a : ℂ, (∃ i ≤ n, critical i a = 0) →
      dist c a = proximity c n → Diameter c a n ε := by
  filter_upwards [earlier s f v b le_rfl q t] with n H
  intro h a m l
  have E := H h a m (by rw [one_mul,l])
  rwa [l,sub_self,← two_mul] at E

public theorem coverage (s : c ∈ exceptional) (v : c ∈ closure centers)
    (b : 1 ≤ B) (q : 0 < ε) (t : ε ≤ 1)
    (h : ∃ᶠ n in atTop, Shielded c n B ∧
      ∃ a : ℂ, (∃ i ≤ n, critical i a = 0) ∧ dist c a = proximity c n ∧
        ¬Diameter c a n ε) : Ample c := by
  by_contra f
  obtain ⟨n,⟨H,a,m,d,g⟩,P⟩ := (h.and_eventually (nearest s f v b q t)).exists
  exact g (P H a m d)

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
