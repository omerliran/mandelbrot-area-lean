module

public import MandelbrotArea.RailLiftMain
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
# Equality of lifted terminal components from stopped codes and signs
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {Z T : Set ℂ} {C R : ℂ → ℂ → ℂ} {s r t y : ℝ}
  {L : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {W : Set ℂ} {P G H : ℂ → ℂ} {x : ℂ} {n : ℕ} {ρ : ℝ}
  {B : ∀ b ∈ M, DiskRoof (D b) (rawBad x n)}
  {ξ : List C(I,ℂ)}

public theorem Arrival.path_physical {J : Set ℝ} (h : s ∈ E.baseInterval) (g : s ∈ J)
    (u : Arrival f p (Passage.leaf_cont h) 0 a β b ω) :
    range u.path ⊆ E.physical J := by
  rw [u.path_range]
  rintro _ ⟨t,m,rfl⟩
  exact Passage.leaf_physical h g ⟨m.1,m.2.trans u.word.ends.2.1.time.2⟩

public theorem Arrival.path_one (u : Arrival f p cL α a β b ω) :
    u.path 1 = L β := by
  simp only [Arrival.path,leafArc,ContinuousMap.coe_mk,leafTime_one]

/-- Matching prefixes and signs force equality of the two actual
terminal islands in the chosen lift of the retained lane. -/
public theorem Arrival.same_island
    (h : s ∈ E.trimmed (roofExceptions B)) (g : r ∈ E.trimmed (roofExceptions B))
    (u : Arrival f p (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β b ω)
    (v : Arrival f p (Passage.leaf_cont (Passage.trimmed_base g)) 0 a β' b ω')
    (e : s ≠ r) (q : S.AtDisks K D) (i : K ⊆ M)
    (k : M.Finite) (t : rawBad x n ⊆ ⋃ z ∈ M, D z)
    (o : Disjoint E.floorSet (rawBad x n)) (c : HasBranches (rawBad x n) E.floorSet C)
    (m : MatchWord M ω ξ) (m' : MatchWord M ω' ξ)
    (w : let T := railTests (rawBad x n) D (reachedMarks ξ b)
         let R := (B b u.word.ends.2.1.mark).choice
         railSigns T C R u.path = railSigns T C R v.path)
    (d : Recovered x n P (E.physical (E.trimmed (roofExceptions B))) G H)
    (j : Projection (punctured (rawPost x n) ρ) P) (l : 0 < ρ)
    (y : rawPost x n ⊆ ball 0 ρ)
    (a₀ : MapsTo (quad x)^[n] (E.start.chart '' E.box) (closedBall 0 ρ))
    (b₀ : MapsTo (quad x)^[n] (D b) W) (z : W ⊆ closedBall 0 ρ) :
    islandAt P W (G (E.leaf s β)) = islandAt P W (G (E.leaf r β')) := by
  have av := u.roof_avoid h g v e q i k (rawBad_finite _ _) t o c m m' w
  obtain ⟨pair,_,sub,_⟩ := u.lane_pair h g v e q i o
  have low := union_subset (E.floor_physical _)
    (union_subset (u.path_physical (Passage.trimmed_base h) h)
      (v.path_physical (Passage.trimmed_base g) g))
  have top := (B b u.word.ends.2.1.mark).join_path (u.good_tip h) (v.good_tip g)
  have maps := b₀.mono_left sub
  rw [← u.path_one,← v.path_one]
  refine pair.same_island d low j l y ?_ av E.floor_preconnected top maps
  rintro x ((b|a)|p)
  · exact a₀ (E.physical_sub _ (low (.inl b)))
  · exact z (maps a)
  · exact a₀ (E.physical_sub _ (low (.inr p)))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
