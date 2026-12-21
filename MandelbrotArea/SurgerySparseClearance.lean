module

public import MandelbrotArea.SurgerySparseResidue
public import MandelbrotArea.TileGrowthLabel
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Uniform separation of a postcritical visit from the other labels
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


open DiameterGrowth
variable {U V S : Set ℂ}

public lemma visit_label (h : Level c q U V) (i : ℕ) :
    critical i c ∈ tile c q U ((i+1)%q) := by
  rw [← zero_start]
  exact h.visit _

public lemma actual_label (s : InfiniteReturns c) (h : Level c q U V)
    (p : j < q) (u : critical i c ∈ tile c q U j) : (i+1)%q = j :=
  (label s h (critical_in_orbit _ i)).unique ⟨Nat.mod_lt _ h.pos,visit_label h i⟩ ⟨p,u⟩

/-- One clearance works for every postcritical visit and every tile
of a fixed renormalization, including a satellite one. -/
public theorem clearance (s : InfiniteReturns c) (h : Level c q U V) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, j < q → ∀ x ∈ tile c q U j,
      dist (critical i c) x ≤ r → (i+1)%q = j := by
  have H : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range q, ∀ j ∈ Finset.range q,
      ∀ a ∈ orbitSet c ∩ tile c q U i, ∀ b ∈ tile c q U j,
      dist a b ≤ r → i = j := by
    apply (Finset.eventually_all _).mpr
    intro i I
    apply (Finset.eventually_all _).mpr
    intro j J
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ _ _ _ _ ↦ e
    have v := Finset.mem_range.mp I
    have w := Finset.mem_range.mp J
    obtain ⟨C,K⟩ := (partition s h).1 i v
    obtain ⟨_,_,P⟩ := (partition s h).1 j w |>.2
    obtain ⟨⟨a,b⟩,⟨A,B⟩,L⟩ := (C.prod (tile_family h w.le).finite).exists_isMinOn
      (K.prod (show (tile c q U j).Nonempty from ⟨_,P⟩))
      (continuous_fst.dist continuous_snd).continuousOn
    have d : 0 < dist a b := dist_pos.mpr fun t ↦
      e ((label s h A.1).unique ⟨v,A.2⟩ ⟨w,t.symm ▸ B⟩)
    filter_upwards [(eventually_lt_nhds d).filter_mono nhdsWithin_le_nhds] with r t z X y Y k
    exact (t.not_ge ((show dist a b ≤ dist z y from L (show (z,y) ∈ (orbitSet c ∩ tile c q U i) ×ˢ tile c q U j from ⟨X,Y⟩)).trans k)).elim
  obtain ⟨r,g,t⟩ := (H.and self_mem_nhdsWithin).exists
  exact ⟨r,t,fun i j w ↦ g _ (Finset.mem_range.mpr (Nat.mod_lt _ h.pos)) _
    (Finset.mem_range.mpr w) _ ⟨critical_in_orbit _ i,visit_label h i⟩⟩
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
