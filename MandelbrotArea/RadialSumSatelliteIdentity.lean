module

public import MandelbrotArea.RadialSumSatelliteRange
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# Full parameter identity and disjoint reciprocal charts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace High
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

public lemma image (g : Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ))
    (b : z ∈ ball (0:ℂ) 1) :
    parentBranch U v z ∈ closedBall (0:ℂ) (1+δ) :=
  g.inner ((reach g l b).2.trans g.deep)

/-- Analytic continuation through the collar identifies the child
parameter map as the composition on the entire disk. -/
public lemma identity (g : Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ)) :
    EqOn (extended U ∘ parentBranch U v) (extended (target (U,v))) (ball 0 1) := by
  have h := branch_contact U v
  exact Renorm.Access.from_attachment
    (fun z b ↦ (g.analytic _ (image g l b)).comp (h.analytic z b))
    (fun _ b ↦ at_circle _ (mem_ball_zero_iff.mp b).le) (at_circle _ norm_one.le) h.near

@[expose] public def coord (U : ↑components) (x : Above Q) := value (U,x.val)

public lemma analytic (U : ↑components) (x : Above Q) :
    AnalyticOnNhd ℂ (coord U x) (ball 0 1) := value_analytic _

public lemma unique (g : Ready U Q δ M) {x y : Above Q}
    (a : z ∈ ball (0:ℂ) 1) (b : w ∈ ball (0:ℂ) 1)
    (l : coord U x z = coord U y w) : x = y ∧ z = w := by
  have r : parentBranch U x.val z = parentBranch U y.val w := inv_inj.mp l
  have h : extended (target (U,x.val)) z = extended (target (U,y.val)) w := by
    rw [← identity g x.property a,← identity g y.property b,comp_apply,comp_apply,r]
  obtain ⟨k,v⟩ := injective a b h
  have j := congrArg Prod.snd k
  exact ⟨Subtype.ext j,v⟩

public theorem joint (g : Ready U Q δ M) (I : Finset (Above Q)) :
    Valence I (coord U) 1 := by
  intro z F k
  apply Finset.card_le_one.mpr
  intro x a y b
  obtain ⟨_,e,l⟩ := k x a
  obtain ⟨_,j,d⟩ := k y b
  obtain ⟨r,t⟩ := unique g e j (l.trans d.symm)
  exact Prod.ext r t

end High
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
