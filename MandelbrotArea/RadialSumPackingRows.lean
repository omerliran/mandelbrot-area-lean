module

public import MandelbrotArea.RadialSumPackingEnergy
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
# Grouping displacements by dynamical period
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

/-- A period of the dynamics shifts the logarithmic grid by this many steps. -/
@[expose] public def width (m : ℕ) := 256*m

@[expose] public def row (m h : ℕ) :=
  Finset.range (width m) ×ˢ Finset.range h

@[expose] public def index (m n l : ℕ) := width m*n + l

@[expose] public def pointAt (m : ℕ) (v : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (index m v.1 v.2.1,v.2.2)

public lemma width_pos (p : 0 < m) : 0 < width m := Nat.mul_pos (by decide) p

public lemma index_le (p : 0 < m) (n l : ℕ) : n ≤ index m n l :=
  (Nat.le_mul_of_pos_left n (width_pos p)).trans (Nat.le_add_right _ _)

public lemma index_next (m n l : ℕ) :
    index m (n+1) l = index m n l + 256*m := by
  unfold index width
  ring

public lemma index_ends (m n : ℕ) : index m n (width m) = index m (n+1) 0 := by
  unfold index
  rw [Nat.mul_succ,Nat.add_zero]

public lemma index_strict (a : n < k) (b : i < width m) (l : ℕ) :
    index m n i < index m k l := by
  have d := Nat.mul_le_mul_left (width m) a
  rw [Nat.mul_succ] at d
  unfold index
  omega

public lemma row_mem {e : ℕ × ℕ} : e ∈ row m h ↔ e.1 < width m ∧ e.2 < h := by
  simp [row]

public lemma pointAt_ne {u v : ℕ × ℕ × ℕ} (a : u.2 ∈ row m h) (b : v.2 ∈ row m h)
    (d : u ≠ v) : pointAt m u ≠ pointAt m v := by
  intro y
  have e : index m u.1 u.2.1 = index m v.1 v.2.1 := congrArg Prod.fst y
  rcases lt_trichotomy u.1 v.1 with k|k|k
  · exact (index_strict k (row_mem.mp a).1 _).ne e
  · apply d
    rw [k] at e
    have p := congrArg Prod.snd y
    exact Prod.ext k (Prod.ext (Nat.add_left_cancel e) p)
  exact (index_strict k (row_mem.mp b).1 _).ne e.symm

public lemma index_limit (p : 0 < m) (l : ℕ) :
    Tendsto (fun n ↦ index m n l) atTop atTop :=
  tendsto_atTop_mono (f:=id) (fun n ↦ index_le p n l) tendsto_id

end Packing

end
end MandelbrotArea.Periods.Renorm
