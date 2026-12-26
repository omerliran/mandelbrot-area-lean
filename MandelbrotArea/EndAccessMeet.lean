module

public import MandelbrotArea.EndAccessEnds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind

/-!
# Boundary collisions would force interior collisions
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
  {G : Passage S}
  {P C H : ℂ → ℂ} {R ε : ℝ} {Z : Set ℂ} {L₀ R₀ : ℂ}

namespace Passage

public theorem nearby (m : z ∈ E.withRims) (k : w ∈ F.withRims)
    (e : E.start.chart z = F.start.chart w) (a : U ∈ 𝓝 z) (b : W ∈ 𝓝 w) :
    ∃ x ∈ U, ∃ y ∈ W, x ∈ E.padded ∧ y ∈ F.padded ∧ E.start.chart x = F.start.chart y := by
  have h : z ∈ band 1 ↔ w ∈ band 1 := by rw [← interior_iff m,← interior_iff k,e]
  by_cases c : z ∈ band 1
  · exact ⟨z,mem_of_mem_nhds a,w,mem_of_mem_nhds b,⟨c,m.2⟩,⟨h.mp c,k.2⟩,e⟩
  have i : Complex.re ⁻¹' {x | E.wide x} ∈ 𝓝 z :=
    (E.wide_open.preimage Complex.continuous_re).mem_nhds m.2
  have j : Complex.re ⁻¹' {x | F.wide x} ∈ 𝓝 w :=
    (F.wide_open.preimage Complex.continuous_re).mem_nhds k.2
  obtain ⟨_,⟨x,⟨⟨u,l⟩,d⟩,rfl⟩,⟨y,⟨⟨v,t₀⟩,p₀⟩,q₀⟩⟩ :=
    (from_end m c).meet (from_end k (mt h.mpr c)) e (inter_mem a i) (inter_mem b j)
  exact ⟨x,u,y,v,⟨d,l⟩,⟨p₀,t₀⟩,q₀.symm⟩

public theorem rims_inj (E : Passage S) : InjOn E.start.chart E.withRims := by
  intro x m y k e
  by_contra n
  obtain ⟨U,W,a,b,d⟩ := t2_separation_nhds n
  obtain ⟨z,u,w,v,l,r,c⟩ := nearby m k e a b
  exact disjoint_left.mp d u ((E.padded_inj l r c).symm ▸ v)

public theorem rims_apart (h : ¬ E.paired F) :
    Disjoint (E.start.chart '' E.withRims) (F.start.chart '' F.withRims) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,m,rfl⟩ ⟨w,k,e⟩
  obtain ⟨_,_,_,_,l,r,c⟩ := nearby m k e.symm univ_mem univ_mem
  exact h (paired_of_padded l r c)

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
