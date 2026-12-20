module

public import MandelbrotArea.TileGrowthLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Wandering continua in the intersection of the towers
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- Intersection over all quadratic-like levels. -/
@[expose] public def core (c : ℂ) : Set ℂ :=
  {x | ∀ (q : ℕ) (U V : Set ℂ), Level c q U V → x ∈ tower c q U}

public lemma core_forward (u : x ∈ core c) (i : ℕ) : point c x i ∈ core c := by
  intro q U V h
  obtain ⟨j,_,J⟩ := u q U V h
  exact ⟨_,Nat.mod_lt _ h.pos,pushed J i⟩

public lemma core_aperiodic (s : InfiniteReturns c) (u : x ∈ core c)
    (p : 0 < i) : point c x i ≠ x := by
  obtain ⟨N,F⟩ := high_periods s i
  obtain ⟨q,l,U,V,r⟩ := frequently_atTop.mp (infinite_iff.mp s) N
  exact F.self_of_nhds q l _ _ r _ (u _ _ _ r) _ p le_rfl

namespace BranchTile

public lemma inside (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :
    limitSet s a ω ⊆ core c :=
  fun _ h _ _ _ g ↦ through_level h g

/-- Each continuum wanders. All its nonnegative iterates are disjoint. -/
public theorem wandering (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :
    Pairwise fun i j : ℕ ↦ Disjoint ((quad c)^[i] '' limitSet s a ω)
      ((quad c)^[j] '' limitSet s a ω) := by
  intro i j d
  let n := max i j + 1
  let D := chain s a ω n
  have M : n ≤ D.period := (increasing s a ω).id_le n
  have I : i < D.period := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left ..)) M
  have J : j < D.period := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right ..)) M
  apply disjoint_left.mpr
  rintro _ ⟨x,X,rfl⟩ ⟨y,Y,e⟩
  have L : point c x i ∈ tile c D.period D.src ((i+(D.index.val+1))%D.period) :=
    pushed (show x ∈ D.region from mem_iInter.mp X n) i
  have R : point c y j ∈ tile c D.period D.src ((j+(D.index.val+1))%D.period) :=
    pushed (show y ∈ D.region from mem_iInter.mp Y n) j
  rw [point,e] at R
  have P := D.level.pos
  have E : (i+(D.index.val+1))%D.period ≠ (j+(D.index.val+1))%D.period := by
    intro h
    have u : i ≡ j [MOD D.period] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    exact d (u.eq_of_lt_of_lt I J)
  exact core_aperiodic s (core_forward (inside s a ω X) i) P
    (point_contact D.level (Nat.mod_lt _ P) (Nat.mod_lt _ P) E L R)

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
