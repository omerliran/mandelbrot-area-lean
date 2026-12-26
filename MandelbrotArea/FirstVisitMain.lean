module

public import MandelbrotArea.FirstVisitTimes
public import MandelbrotArea.FirstVisitSelect
public import MandelbrotArea.FirstVisitPrevious
public import MandelbrotArea.FirstVisitSmall
public import MandelbrotArea.FirstVisitGroup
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
# First targets with short prefixes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}

/-- Enough distinct first targets remain after removing the foot.
Each can be treated with every other leaf that reaches that target
in at most the same number of distinct visits. -/
public theorem LiftedLane.select_early (d : LiftedLane E B x n U P G F J i Y)
    (j : s ∈ J) (p₀ : t ≤ 1) (k : (E.met B P G s t).Finite)
    (b₀ : h+1 ≤ (E.met B P G s t).ncard) :
    ∃ V ⊆ E.met B P G s t, V.Finite ∧ h ≤ V.ncard ∧
      ∀ T ∈ V, ∃ u ≤ t, EarlyHit E B P G J h T s u := by
  obtain ⟨θ,a₀⟩ := d.hit_times j p₀
  obtain ⟨W,r,c,q₀⟩ := first_subset (f := θ) k b₀
  have f₀ := k.subset r
  refine ⟨W \ {Y},sdiff_subset.trans r,f₀.subset sdiff_subset,?_,?_⟩
  · simpa [c] using pred_ncard_le_ncard_sdiff_singleton W Y
  intro T u₀
  exact ⟨θ T,(a₀.time T (r u₀.1)).2,
    a₀.early d j p₀ f₀ c u₀.1 (r u₀.1) u₀.2 (q₀ T u₀.1)⟩

/-- There is a genuine physical gap immediately before a first hit.
It changes the lifted component, including in the case of tangency. -/
public theorem EarlyHit.gap [Finite Idx] (a₀ : EarlyHit E B P G J h T s t)
    (l : LiftedLane E B x n U P G F J i Y) (p₀ : DiskMatch B x n M D) :
    ∃ r a z, DiskGap M D (E.leaf s) r t a z ∧ E.rise G s r ∈ B.others P T ∧
      ∀ u ∈ Ioo r t, P (E.rise G s u) ∈ B.region := by
  obtain ⟨r,p,w,b₀⟩ := a₀.first.previous l a₀.target
  have j := a₀.first.good
  have m := a₀.first.time
  have i₀ : t ∈ Icc (0:ℝ) 1 := ⟨m.1.le,m.2⟩
  have i₁ : r ∈ Icc (0:ℝ) 1 := ⟨p.1,p.2.le.trans m.2⟩
  obtain ⟨a,r₁⟩ := (p₀.hit_iff l.recovers (l.sub j) j i₁).mp w.2.1
  obtain ⟨z,r₂⟩ := (p₀.hit_iff l.recovers (l.sub j) j i₀).mp
    (Layout.lifted_exterior a₀.target a₀.first.stop)
  refine ⟨r,a,z,⟨r₁,r₂,p.2,?_⟩,w,b₀⟩
  intro u e x e₁ e₂
  have i₂ : u ∈ Icc (0:ℝ) 1 := ⟨p.1.trans e.1.le,e.2.le.trans m.2⟩
  exact (p₀.hit_iff l.recovers (l.sub j) j i₂).mpr ⟨x,i₂,e₁,e₂⟩ (b₀ u e)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
