module

public import MandelbrotArea.TileGrowthFork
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
# Disjointness of the limits even at finite-level contacts
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

namespace BranchTile

variable {s : InfiniteReturns c} {a : BranchTile c t} {ω τ : ℕ → Bool}

public lemma increasing (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :
    StrictMono fun n ↦ (chain s a ω n).period :=
  strictMono_nat_of_lt_succ (fun n ↦ (step s a ω n).1)

public lemma aperiodic (h : x ∈ limitSet s a ω) (p : 0 < m) : point c x m ≠ x := by
  obtain ⟨N,F⟩ := high_periods s m
  have L : N ≤ (chain s a ω N).period := (increasing s a ω).id_le N
  exact F.self_of_nhds _ L _ _ (chain s a ω N).level x
    ((chain s a ω N).in_tower (mem_iInter.mp h N)) _ p le_rfl

public lemma through_level (h : x ∈ limitSet s a ω) (g : Level c q U V) :
    x ∈ tower c q U := by
  obtain ⟨N,F⟩ := eventually_atTop.mp (divisibility s q)
  have L : N ≤ (chain s a ω N).period := (increasing s a ω).id_le N
  have R := (chain s a ω N).level
  exact tower_nested g R (F _ L _ le_rfl ⟨_,_,g⟩ ⟨_,_,R⟩)
    ((chain s a ω N).in_tower (mem_iInter.mp h N))

public theorem separate (s : InfiniteReturns c) (a : BranchTile c t) :
    Pairwise (fun ω τ ↦ Disjoint (limitSet s a ω) (limitSet s a τ)) := by
  intro ω τ d
  have U : ∃ n, ω n ≠ τ n := not_forall.mp (fun e ↦ d (funext e))
  let n := Nat.find U
  have F (j : ℕ) (l : j ≤ n) : chain s a ω j = chain s a τ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have G : ω j = τ j := not_not.mp (Nat.find_min U (show j < n from l))
      rw [chain,chain,ih (by omega),G]
  apply disjoint_left.mpr
  intro z X Y
  have A := mem_iInter.mp X (n+1)
  have B₀ := mem_iInter.mp Y (n+1)
  rw [chain,F n le_rfl] at A
  exact aperiodic X (next s (chain s a τ n) (ω n)).level.pos
    ((fork s (chain s a τ n)).choose_spec.2 (Nat.find_spec U) z ⟨A,B₀⟩)

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
