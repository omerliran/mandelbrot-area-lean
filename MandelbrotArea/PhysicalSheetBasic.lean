module

public import MandelbrotArea.EndReversalMain
public import MandelbrotArea.RayStripSign
public import MandelbrotArea.MarkedJoinPeripheral
public import MandelbrotArea.FiniteExteriorRepresentative
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The physical inverse sheet and all its inverse marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}

/-- One lift of the disk projection through the physical map. -/
public structure PhysicalSheet (S : Layout Idx) (Q G : ℂ → ℂ) : Prop where
  cont : ContinuousOn G disk
  over : ∀ z ∈ disk, Q (G z) = S.proj z

/-- All inverse marks are retained, and both cap neighborhoods are
full preimages. No connectedness of those preimages is assumed. -/
public structure FullClass (Q G : ℂ → ℂ) (X Y : Side S) (r : ℝ) (τ : C(I,ℂ)) : Prop where
  first : Q (τ 0) ∈ S.marks
  last : Q (τ 1) ∈ S.marks
  caps : ∃ i k, X.atLabel i ∧ Y.atLabel k ∧
    CapWitness (Q ⁻¹' S.marks) (Q ⁻¹' S.pool i r) (Q ⁻¹' S.pool k r)
      (τ 0) (τ 1) G X Y r τ

public theorem FullClass.horizontal (h : FullClass Q G X Y r τ) :
    Horizontal (Q ⁻¹' S.marks) τ := by
  obtain ⟨_,_,_,_,c⟩ := h.caps
  exact c.horizontal h.first h.last

public theorem PhysicalSheet.avoids (h : PhysicalSheet S Q G) (a : z ∈ disk) :
    G z ∉ Q ⁻¹' S.marks := by
  rw [mem_preimage,h.over _ a]
  exact disjoint_left.mp S.avoids_marks (S.cover.into a)

public theorem push_cont (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) :
    Continuous (P ∘ quad x)^[j] :=
  (P.continuous.comp (show Continuous (quad x) by unfold quad; fun_prop)).iterate j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
