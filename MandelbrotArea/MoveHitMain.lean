module

public import MandelbrotArea.MoveHitIsland
public import MandelbrotArea.MoveHitCard
public import MandelbrotArea.MoveHitMet
public import MandelbrotArea.MoveHitLane
public import MandelbrotArea.MoveHitFirst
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
# First visits and their buffer survive a common change of lift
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
  {w : ℂ} {ι : Type} {m : ℕ}

public theorem LiftedLane.early_move (l : LiftedLane E B x n U P G F J i Y)
    (d : Deck P Q) (k : T ∈ B.lifted P) :
    EarlyHit E B P (Q ∘ G) J h (Q '' T) s t ↔ EarlyHit E B P G J h T s t := by
  have p := l.first_move (s := s) (t := t) d k
  have c := d.card_move (B := B) (𝒱 := E.met B P G s t) (fun _ w => w.1)
  have e (g : FirstOn E G J T s t) :=
    l.met_move d g.good g.time.2 (fun _ w => d.lifted_image w)
  constructor
  · intro a₀
    have g := p.mp a₀.first
    refine ⟨k,g,c.1.mp ?_,?_⟩
    · rw [← e g]
      exact a₀.finite
    · rw [← c.2,← e g]
      exact a₀.small
  · intro a₀
    refine ⟨d.lifted_image k,p.mpr a₀.first,?_,?_⟩
    · rw [e a₀.first]
      exact c.1.mpr a₀.finite
    · rw [e a₀.first,c.2]
      exact a₀.small

public theorem LiftedLane.base_move (l : LiftedLane E B x n U P G F J i Y)
    (d : Deck P Q) (k : T ∈ B.lifted P) :
    E.earlyBase B P (Q ∘ G) J h (Q '' T) = E.earlyBase B P G J h T := by
  ext s
  exact exists_congr fun _ => l.early_move d k

/-- The same open prefix position belongs to a buffered patch after
the entire lift is changed. Both cuts count precisely the same set
of first hits. -/
public theorem EarlyHit.moved_patch (g : EarlyHit E B P G J h T s t)
    (l : LiftedLane E B x n U P G F J i Y) (d : Deck P Q)
    (a₀ : s ∈ bufferedBase (E.earlyBase B P G J h T)) (r₀ : r ∈ Ioo 0 t) :
    ∃ b₀ : BufferedLane A B x n U P h (Q '' T),
      E.leaf s r ∈ b₀.patch ∧ b₀.G = Q ∘ G := by
  have a := (l.early_move d g.target).mpr g
  exact ⟨⟨E,_,_,J,i,_,l.move d (d.lifted_image l.start.lifted),a.target⟩,
    ⟨s,g.first.good,by rwa [l.base_move d g.target],r,⟨r₀.1,r₀.2.trans_le g.first.time.2⟩,
      disjoint_left.mpr (by
        rintro _ ⟨v,w,rfl⟩
        exact a.first.before v ⟨w.1,w.2.trans_lt r₀.2⟩),rfl⟩,rfl⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
