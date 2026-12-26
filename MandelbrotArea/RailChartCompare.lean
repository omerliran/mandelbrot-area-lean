module

public import MandelbrotArea.RailChartMain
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
# One shared point forces a starting component among the visits
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}
  {U' W' K' : Set ℝ} {R : Set (ℝ × ℝ)}
  {F H : ℂ → ℂ} {z w : ℂ}
open scoped ENNReal
variable {D Z Y₀ : Set ℂ} {f : ℂ → ℂ}
  {n : ℕ} {x₀ : ℂ} {i : Idx} {E' : Passage A}
  {G' F' : ℂ → ℂ} {Z₀ Y₁ : Set ℂ} {j : Idx}
  {u v c d : ℝ}

/-- At one common point away from the terminal, either the two
starting components agree or one occurs among the possible visits
of the other group. The witnesses need only avoid the terminal up
to the point. They need not themselves reach it. -/
public theorem LiftedLane.common_point [Finite Idx]
    (l : LiftedLane E B x₀ n D P G F J i Y)
    (r₀ : LiftedLane E' B x₀ n D P G' F' T j Y₁)
    (p : s ∈ bufferedBase (E.earlyBase B P G J h Z))
    (q : t ∈ bufferedBase (E'.earlyBase B P G' T h Z))
    (a₀ : s ∈ J) (b₀ : t ∈ T) (u₀ : u ∈ Ioc (0:ℝ) 1) (v₀ : v ∈ Ioc (0:ℝ) 1)
    (w₀ : Disjoint (E.rise G s '' Icc 0 u) Z)
    (w₁ : Disjoint (E'.rise G' t '' Icc 0 v) Z)
    (e : E.rise G s u = E'.rise G' t v) :
    Y = Y₁ ∨ Y ∈ E'.prefixPool B P G' (EarlyHit E' B P G' T h Z) ∨
      Y₁ ∈ E.prefixPool B P G (EarlyHit E B P G J h Z) := by
  obtain ⟨a,⟨u₁,f⟩,b,⟨v₁,g⟩,c,⟨u₂,f'⟩,d,⟨v₂,g'⟩,j₀,k₀,m⟩ := l.select_pair r₀ p q
  by_cases i₀ : Y ∈ E'.prefixPool B P G' (EarlyHit E' B P G' T h Z)
  · exact .inr (.inl i₀)
  by_cases i₁ : Y₁ ∈ E.prefixPool B P G (EarlyHit E B P G J h Z)
  · exact .inr (.inr i₁)
  have y₀ := short_avoids f' g' l.start.lifted i₀
  have y₁ := short_avoids f g r₀.start.lifted i₁
  have dis := short_disjoint (l.sub f.first.good) (l.sub g.first.good)
    (r₀.sub f'.first.good) (r₀.sub g'.first.good) f.first.time.2 g.first.time.2
    f'.first.time.2 g'.first.time.2 l.start.feet r₀.start.feet y₀ y₁ m
  obtain ⟨K,d₀⟩ := l.witness f.target f.first g.first a₀ j₀ u₀ w₀
  obtain ⟨K',d₁⟩ := r₀.witness f'.target f'.first g'.first b₀ k₀ v₀ w₁
  rw [e] at d₀
  rcases l.layout.alternative l.start.lifted r₀.start.lifted d₀ d₁
      (l.start_apart p).2 (r₀.start_apart q).2 dis with eq|a|b
  · exact .inl eq
  · exact (i₀ (short_in_pool f' g' l.start.lifted a)).elim
  exact (i₁ (short_in_pool f g r₀.start.lifted b)).elim

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
