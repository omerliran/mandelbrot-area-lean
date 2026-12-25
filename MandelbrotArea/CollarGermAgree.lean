module

public import MandelbrotArea.CollarGermBuffer
public import MandelbrotArea.TransverseCoverCovered
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Germs of the dynamics suffice to match principal labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Collar
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {n m i k : ℕ}
variable {ι : Type} [TopologicalSpace ι] {s : ι} {F G : ι → ℂ → ℂ} {J L : ι → Set ℂ}

public theorem Buffer.agree (d : Buffer F s U) (e : Buffer G s V)
    (o : IsOpen U) (v : IsOpen V) (eq : filled (F s) U = filled (G s) V)
    (h : ∀ x ∈ filled (F s) U, ∀ᶠ p : ι × ℂ in 𝓝 (s,x),
      F p.1 p.2 = G p.1 p.2) :
    ∀ᶠ t in 𝓝 s, filled (F t) U = filled (G t) V ∧
      ∃ D : Set ℂ, IsOpen D ∧ filled (F t) U ⊆ D ∧ EqOn (F t) (G t) D := by
  have a := d.restrict (G:=G) (J:=fun _ ↦ V) (by
    intro x i
    have m : x ∈ filled (G s) V := eq ▸ i
    exact (continuousAt_snd.eventually (v.eventually_mem (m 0))).and (h x i))
  have b := e.restrict (G:=F) (J:=fun _ ↦ U) (by
    intro x i
    rw [← eq] at i
    exact (continuousAt_snd.eventually (o.eventually_mem (i 0))).and ((h x i).mono fun _ j ↦ j.symm))
  filter_upwards [a,b] with t l k
  exact ⟨Subset.antisymm l.1 k.1,l.2⟩

/-- Compare possibly different principal choices for different maps that
agree as germs near the same filled set. -/
public lemma compare {H H' : ℂ ≃ₜ ℂ} (i : Principal f U a H) (j : Principal g V b H')
    (e : filled f U = filled g V)
    (h : ∃ D : Set ℂ, IsOpen D ∧ filled f U ⊆ D ∧ EqOn f g D) :
    (a ∈ M ↔ b ∈ M) ∧ (a ∈ M → a = b) := by
  have m : a ∈ M ↔ b ∈ M := by rw [i.critical,j.critical,e]
  refine ⟨m,fun k ↦ ?_⟩
  obtain ⟨D,o,l,q⟩ := h
  exact Bridge.compare_charts k (m.mp k) (i.chart k) (j.chart (m.mp k))
    (Bridge.identical _) (by simpa using e) o l (fun _ r ↦ q r)

end Collar
end
end MandelbrotArea.Periods.Parapuzzle
