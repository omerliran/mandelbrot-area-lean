module

public import MandelbrotArea.PrimaryMotionClosing
public import MandelbrotArea.PrimaryMotionPlacement
public import MandelbrotArea.PrimaryMotionStep
public import MandelbrotArea.PrimaryMotionPocket
public import MandelbrotArea.PrimaryMotionWeak
public import MandelbrotArea.PrimaryMotionCompact
public import MandelbrotArea.ReturnFrameClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# Transfer along converging weak witnesses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {F : ℂ ≃ₜ ℂ}
  {α : I → ℂ} {R B : I → ℂ ≃ₜ ℂ}

/-- Transport a specified push to a nearby parameter. Both supports
are contained in one fixed compact subset of the original target. -/
public theorem Weak.transport (h : Weak b m n x ψ φ) (p : 0 < m)
    (a : Push m x (physical m x '' (φ '' disk)) P) :
    ∃ K, IsCompact K ∧ K ⊆ physical m x '' (φ '' disk) ∧ ∀ᶠ y in 𝓝 x,
      ∃ Q, Push m y K Q ∧ (Expires m x P ↔ Expires m y Q) := by
  obtain ⟨K,k,s,f⟩ := h.pocket.motion a
  refine ⟨K,k,s,?_⟩
  filter_upwards [f,place_near h.distinct_labels] with y u v
  obtain ⟨R,g,o,t,q,w⟩ := u
  obtain ⟨B,l,i,j⟩ := v
  have pl (r : I) : Places m x (travel x y r) (B r) := j r
  have z : Track m (travel x y) B R := by
    refine ⟨travel_cont _ _,l,g,i,fun r => ?_,fun r => ?_⟩
    · rw [travel_start]
      exact pl r
    apply cycle_of_support _ (t r) (q r) (fun a b h => w a b h r)
    intro i j d e eq
    rw [← pl r i d,← pl r j e] at eq
    exact h.distinct_labels d e ((B r).injective eq)
  have val := t 1
  have same := z.expires_iff p
  rw [travel_end] at val
  rw [travel_start,travel_end,o] at same
  exact ⟨R 1,⟨val,K,k,Subset.rfl,q 1⟩,same⟩

public theorem Push.enlarge (a : Push m x D P) (s : D ⊆ E) : Push m x E P := by
  obtain ⟨K,k,u,f⟩ := a.support
  exact ⟨a.value,K,k,u.trans s,f⟩

/-- Invariance along a convergent ultrafilter of weak witnesses.
The witnesses need not vary continuously in the parameter. -/
public theorem limit_transport (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    {A T : ℂ → ℂ → ℂ} (p : 0 < m)
    (v : ∀ᶠ y in (u : Filter ℂ), Weak b m n y (A y) (T y)) :
    ∃ ψ φ, Weak b m n x ψ φ ∧ ∀ᶠ y in (u : Filter ℂ),
      ∃ P Q, Push m x (physical m x '' (φ '' disk)) P ∧
        Push m y (physical m y '' (T y '' disk)) Q ∧
        (Expires m x P ↔ Expires m y Q) := by
  obtain ⟨ψ,φ,h,_,c⟩ := weak_limit u (X := id) (tendsto_id.mono_right l) v
  obtain ⟨P,a⟩ := h.pocket.push
  obtain ⟨K,k,s,e⟩ := h.transport p a
  have mem := physical_persists u l h.base.ne h.base.target
    (v.mono fun _ w => w.base.target) c k s
  refine ⟨ψ,φ,h,?_⟩
  filter_upwards [mem,e.filter_mono l] with y sub q
  obtain ⟨Q,d,o⟩ := q
  exact ⟨P,Q,a,d.enlarge sub,o⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
