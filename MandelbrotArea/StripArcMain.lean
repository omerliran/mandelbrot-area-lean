module

public import MandelbrotArea.StripArcNormalize
public import MandelbrotArea.StripArcPlace
public import MandelbrotArea.StripArcHeight
public import MandelbrotArea.StripArcShift
public import MandelbrotArea.StripArcWidth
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
# Ordinary returns identify the actual auxiliary components
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {P C G F : ℂ → ℂ} {U V W B K Y Z T : Set ℂ}
  {x y z : ℂ} {r R : ℝ} {t : I} {L : I → ℂ} {H : I × I → ℂ}
  {Idx : Type} {A S : Layout Idx} {i : Idx} {Γ : ℂ → ℂ} {δ ε : ℝ}
  {n : ℕ} {a b : I} {φ : I → ℂ}
  {X D : Side S} {Q g : ℂ → ℂ} {η : C(I,ℂ)} {v : I → ℂ} {k : ℤ}

/-- The physical inverse and the strip coordinate change together
when the terminal side is normalized. The side at departure decides
which horizontal edge is approached. -/
public theorem RimLift.strip_arc (h : RimLift S Q G η v)
    (e : D.atLabel i) (l : LowStart X v) (u : LowFinish D v) :
    ∃ F φ, PhysicalSheet S Q F ∧ StripArc S i Q η φ ∧
      EqOn (F ∘ (S.side i).lift ∘ φ) η (Ioo 0 1) ∧
      (X = D → LowDeparture φ) ∧ (X ≠ D → HighDeparture φ) := by
  obtain ⟨g,d,b₀,F,f,t₀⟩ := h.to_side e u
  refine ⟨F,_,f.sheet,f.terminal t₀,f.physical_arc i,?_,?_⟩
  · rintro rfl
    have m := (l.move d).low
    rwa [b₀] at m
  intro w
  have m := l.high_move (fun e₀ => w (Side.arc_ext e₀)) d
  rwa [b₀] at m

/-- Returning to the lower edge in one ordinary strip identifies
the two endpoint lifts above the closed target. -/
public theorem StripArc.returns (f : StripArc S i Q η φ) (v₀ : LowDeparture φ)
    (d : StripRoom S i V R r δ) (p : 0 < R)
    (q : Projection (punctured V R) P) (k₀ : V.Finite)
    (v₁ : V ⊆ ball (0:ℂ) R) (j : Disjoint S.region V)
    (c : Continuous L) (w : ∀ t, L t ∈ disk)
    (e : ∀ t, P (L t) = Q (η t))
    (b₀ : MapsTo (P ∘ L) (Ioo 0 1) (ball 0 R))
    (a₀ : P (L 0) ∈ S.island i) (a₁ : P (L 1) ∈ S.island i) :
    L 1 ∈ islandAt P (S.island i) (L 0) := by
  obtain ⟨t,m⟩ := nonempty_Ioo.mpr (show (0:I) < 1 from zero_lt_one)
  have z : EqOn (S.strip i ∘ φ) (P ∘ L) (Ioo 0 1) :=
    fun y h => (f.projects h).trans (e y).symm
  have y : P (L t) = radialCut R (S.strip i (φ t)) := by
    rw [show S.strip i (φ t) = P (L t) from z m]
    exact (radialCut_fix p (mem_ball_zero_iff.mp (b₀ m)).le).symm
  obtain ⟨Γ,h,g⟩ := S.anchor i q k₀ p v₁ j (f.into m) (w t) y
  have a := h.match_path p q k₀ c w b₀ f.cont f.into z m g.symm
  refine d.attached q k₀ p h (d.at_zero p h c ⟨w 0,a₀⟩ ?_)
    (d.at_one p h c ⟨w 1,a₁⟩ ?_)
  · filter_upwards [v₀ δ d.pos,Ioo_mem_nhdsGT (show (0:I) < 1 from zero_lt_one)] with y l u
    exact ⟨φ y,l,(a u).symm⟩
  filter_upwards [f.finish δ d.pos,Ioo_mem_nhdsLT (show (0:I) < 1 from zero_lt_one)] with y l u
  exact ⟨φ y,l,(a u).symm⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
