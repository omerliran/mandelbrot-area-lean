module

public import MandelbrotArea.RawSheetSquare
public import MandelbrotArea.RawSheetUnique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovery of physical points by one analytic sheet on the covering disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a x y z w : ℂ} {K U V Z T : Set ℂ} {P Q F G g : ℂ → ℂ}
  {R r s u : ℝ} {J : Set ℝ} {t : I}
  {j n k : ℕ} {H : ℂ → ℂ} {X : Type} [TopologicalSpace X]
  {A : Set X} {f h : X → ℂ} {v : X}

/-- Lift the projection by taking successive roots. A zero at any
intermediate step would give an omitted positive iterate of zero. -/
public theorem rawSheet_through (q : Projection U P) (m : Disjoint U (rawPost x n))
    (i : z ∈ disk) (e : (quad x)^[n] a = P z) :
    ∃ F, RawSheet x n P F ∧ F z = a := by
  induction n generalizing a with
  | zero => exact ⟨P,⟨q.analytic,fun _ _ => rfl⟩,e.symm⟩
  | succ n ih =>
    obtain ⟨G,d,u⟩ := ih (m.mono_right (rawPost_mono x (Nat.le_succ n)))
      (a := quad x a) e
    have t (w : ℂ) (y : w ∈ disk) : G w ≠ x := by
      intro b
      apply disjoint_left.mp m (q.into y)
      refine mem_rawPost.mpr ⟨n+1,⟨Nat.succ_pos _,le_rfl⟩,?_⟩
      rw [iterate_succ_apply,show quad x 0 = x by simp [quad],← d.over w y,b]
    obtain ⟨F,r,c,h⟩ := quad_branch d.analytic t i u.symm
    refine ⟨F,⟨r,?_⟩,c⟩
    intro w y
    rw [iterate_succ_apply,h w y,d.over w y]

/-- Specifying the point over just one actual position suffices on
the whole connected set, including the bottom between retained leaves. -/
public theorem LiftsOn.recover (d : LiftsOn P K (quad x)^[n] G)
    (q : Projection U P) (m : Disjoint U (rawPost x n)) (k : IsConnected K) :
    ∃ F, RawSheet x n P F ∧ LeftInvOn F G K := by
  obtain ⟨z,i⟩ := k.nonempty
  obtain ⟨F,b,h⟩ := rawSheet_through q m (d.into i) (d.proj _ i).symm
  have y : EqOn (F ∘ G) id K := by
    refine raw_unique n k.isPreconnected (b.analytic.continuousOn.comp d.cont d.into)
      continuousOn_id (fun _ j => (b.over _ (d.into j)).trans (d.proj _ j)) ?_ i h
    intro a c
    change a ∉ rawBad x n
    rw [rawBad,mem_preimage,← d.proj a c]
    exact disjoint_left.mp m (q.into (d.into c))
  exact ⟨F,b,fun _ t => y t⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
