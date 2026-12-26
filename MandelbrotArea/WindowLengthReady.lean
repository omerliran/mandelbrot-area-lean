module

public import MandelbrotArea.WindowLengthTilt
public import MandelbrotArea.WindowLengthOccur
public import MandelbrotArea.WindowLengthEnds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Strict comparisons above every omitted horizontal point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}
  {k l : Lane S × Bool} {A B : Entry S}

namespace Layout

public theorem flat_better (m : z ∈ S.flat i) (a : E.start = S.side i) :
    0 < ‖unfoldLevel z‖^2 + 2*E.far*(unfoldLevel z).re + E.near*E.far := by
  have j := (flat_angle m).2.2
  have f := E.data.near_pos.trans E.data.far
  have k := mul_lt_mul_of_pos_left j f
  rw [unfold_norm] at k ⊢
  rcases Passage.near_end (omits m.1 a) with b|b
  · linarith only [k,mul_le_mul_of_nonneg_left b f.le,sq_nonneg (Real.exp (π*z.re))]
  · linarith only [k,mul_le_mul_of_nonneg_left b (Real.exp_pos (π*z.re)).le,
      mul_pos E.data.near_pos f]

public theorem flat_ready (m : z ∈ S.flat i) : (S.side i).ready z := by
  obtain ⟨b,n,-⟩ := flat_angle m
  have h := (S.side i).lifted b
  refine ⟨b,?_,?_⟩
  · intro Y d
    obtain ⟨E,l,r⟩ := (S.side i).join Y d.symm
    have k := E.data
    rw [l,r] at k
    exact (k.lead ((S.side i).into b) h).mpr (flat_better m l)
  · change ((S.side i).coord _).re / ((S.side i).coord _).im < 0
    rw [h]
    exact div_neg_of_neg_of_pos n (unfold_up b)

public theorem flat_inj (S : Layout Idx) (i : Idx) : InjOn (S.side i).chart (S.flat i) :=
  fun _ m _ a e => ready_inj (flat_ready m) (flat_ready a) m.1.1 a.1.1 e

public theorem gap_inside (S : Layout Idx) (i : Idx) : S.gapPatch i ⊆ S.core := by
  rintro _ ⟨z,m,rfl⟩
  exact Side.ready_core (flat_ready m)

public theorem gap_apart (S : Layout Idx) : Pairwise (fun i j => Disjoint (S.gapPatch i) (S.gapPatch j)) := by
  intro i j n
  apply disjoint_left.mpr
  rintro _ ⟨z,m,rfl⟩ ⟨w,b,e⟩
  exact n (ready_eq (flat_ready m) (flat_ready b) e.symm)

end Layout

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
