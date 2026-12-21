module

public import MandelbrotArea.RadialSumPackingKoebe
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# A disjoint family of disks in the dynamical plane
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

@[expose] public def spot (c : ℂ) (W : ℕ → ℂ) (e : ℕ × ℕ) :=
  path c (W e.2) (ratio^e.1)

@[expose] public def size (c : ℂ) (W : ℕ → ℂ) (e : ℕ × ℕ) :=
  radius c (W e.2) (ratio^e.1)

@[expose] public def tile (c : ℂ) (W : ℕ → ℂ) (e : ℕ × ℕ) :=
  ball (spot c W e) (size c W e)

public lemma disjoint (s : c ∈ M) (a : Angles m h W) (o : Clear W h n)
    (u : Clear W h i) (b : j < h) (d : k < h) (e : (n,j) ≠ (i,k)) :
    Disjoint (tile c W (n,j)) (tile c W (i,k)) := by
  rw [Set.disjoint_left]
  intro z v y
  obtain ⟨x,l,rfl⟩ := contained s (a.unit j) (pow_pos ratio_pos n) o.small v
  obtain ⟨w,t,m⟩ := contained s (a.unit k) (pow_pos ratio_pos i) u.small y
  have E := slice_inj s (pad_room (a.unit _) (pow_pos ratio_pos _) u.small t)
    (pad_room (a.unit _) (pow_pos ratio_pos _) o.small l) m
  exact Set.disjoint_left.mp (separated a o u b d e) l (E ▸ t)

public lemma disjoint_tiles (s : c ∈ M) (a : Angles m h W) (o : Clear W h N)
    {I : Finset (ℕ × ℕ)} (b : ∀ e ∈ I, N ≤ e.1 ∧ e.2 < h) :
    (I : Set (ℕ × ℕ)).PairwiseDisjoint (tile c W) := by
  rintro ⟨n,j⟩ u ⟨i,k⟩ v e
  exact disjoint s a (o.mono (b _ u).1) (o.mono (b _ v).1) (b _ u).2 (b _ v).2 e

end Packing

end
end MandelbrotArea.Periods.Renorm
