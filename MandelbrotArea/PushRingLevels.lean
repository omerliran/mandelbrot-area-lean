module

public import MandelbrotArea.PushRingCoverage
public import MandelbrotArea.ClearCore
public import MandelbrotArea.RealCoverage
public import MandelbrotArea.RealJets
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Return tests on connected little filled sets and on real levels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

/-- At these levels the derivative bound follows from a connected invariant set. -/
public theorem core_coverage (s : InfiniteReturns c)
    (h : ∃ᶠ n in atTop, (∃ R K, Clear.Core c n R K) ∧ Leap c n) : Ample c := by
  apply coverage s (by norm_num : (0:ℝ) < 16)
  apply h.mono
  rintro n ⟨⟨_,_,v⟩,w⟩
  exact ⟨v.multiplier,w⟩

@[expose] public def SmallLevel (c : ℂ) (n : ℕ) :=
  ∃ (U V : Set ℂ) (B : ℝ), Level c (n+1) U V ∧ 0 < B ∧ clearance c n B ∧
    (∀ z ∈ filled ((quad c)^[n+1]) U, 5*‖z‖ ≤ B) ∧
    2^74*(depth (n+1):ℝ)^8*((n:ℝ)+1)^12 * ‖critical n c‖ ≤ B^5

public theorem levels (h : ∃ᶠ n in atTop, SmallLevel c n) :
    InfiniteReturns c ∧ c ∈ exceptional ∧ Ample c := by
  have s : InfiniteReturns c := by
    apply h.mono
    rintro n ⟨U,V,_,l,_⟩
    exact ⟨U,V,l.restriction,l.critical⟩
  refine ⟨s,s.exceptional_mem,core_coverage s ?_⟩
  apply h.mono
  rintro n ⟨U,V,B,l,p,u,j,t⟩
  refine ⟨⟨_,_,Clear.of_level l (by positivity : 0 < B/5) ?_ ?_⟩,B,p,u,t⟩
  · exact fun z w ↦ by linarith only [j z w]
  exact fun i w ↦ by linarith only [u i w]

open Renorm.RealBounds
variable {d : ℝ} {q : ℕ}

@[expose] public def RealLeap (d : ℝ) (q : ℕ) :=
  ∃ B : ℝ, 0 < B ∧ (∀ i, 0 < i → i < q → B ≤ |Q d i|) ∧
    2^74 * (depth q:ℝ)^8 * (q:ℝ)^12 * |Q d q| ≤ B^5

public lemma RealLeap.complex (h : RealLeap d (n+1)) : Leap d n := by
  obtain ⟨B,p,u,y⟩ := h
  refine ⟨B,p,?_,?_⟩
  · intro i l
    rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
    exact u (i+1) (by omega) (by omega)
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
  push_cast at y
  exact y

public theorem real_levels (h : ∃ᶠ q in atTop, HasLevel d q ∧ RealLeap d q) :
    InfiniteReturns d ∧ (d:ℂ) ∈ exceptional ∧ Ample d := by
  have a : UnboundedLevels d := h.mono (fun _ v ↦ v.1)
  refine ⟨a.infinite,a.infinite.exceptional_mem,coverage a.infinite
    (by norm_num : (0:ℝ) < 172/3) (frequently_atTop.mpr ?_)⟩
  intro j
  obtain ⟨q,b,t,w⟩ := frequently_atTop.mp h (j+1)
  have r : Row d q := ⟨a,Or.inr t⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  exact ⟨n,by omega,r.multiplier.2.le,w.complex⟩

public theorem real_obstruction (v : ¬ Ample d) :
    ∀ᶠ q in atTop, HasLevel d q → ∀ B : ℝ, 0 < B →
      (∀ i, 0 < i → i < q → B ≤ |Q d i|) →
        B^5 < 2^74 * (depth q:ℝ)^8 * (q:ℝ)^12 * |Q d q| := by
  have h := not_frequently.mp (fun h ↦ v (real_levels (d:=d) h).2.2)
  filter_upwards [h] with i y l B b u
  exact lt_of_not_ge fun t ↦ y ⟨l,B,b,u,t⟩

end Rings

end
end MandelbrotArea.Periods.Pushforward
