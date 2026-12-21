module

public import MandelbrotArea.RadialSumPackingRows
public import MandelbrotArea.OrbitQuotient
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
# The iterate acts by a shift of the ray grid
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

@[expose] public def X (c : ℂ) (m : ℕ) (W : ℕ → ℂ) (n l j : ℕ) :=
  path c (W j) (ratio^index m n l)

public lemma dynamics (s : c ∈ M) (a : Angles m h W) (n l j : ℕ) :
    point c (X c m W (n+1) l j) m = X c m W n l (j+1) := by
  unfold X
  rw [path_iter s (a.unit j) (pow_pos ratio_pos _),index_next,expand_time,a.step]

public lemma dynamics_diff (s : c ∈ M) (a : Angles m h W)
    (b : point c p m = p) (n l j : ℕ) :
    X c m W n l (j+1) - p =
      secant c (X c m W (n+1) l j) p m * (X c m W (n+1) l j-p) := by
  have e := ReturnJet.secant_id c (X c m W (n+1) l j) p m
  rw [(state _ _ _).1,(state c p m).1] at e
  change point c (X c m W (n+1) l j) m - point c p m = _ at e
  rwa [dynamics s a,b] at e

public lemma dynamics_dist (s : c ∈ M) (a : Angles m h W)
    (b : point c p m = p) (n l j : ℕ) :
    dist (X c m W n l (j+1)) p =
      ‖secant c (X c m W (n+1) l j) p m‖ * dist (X c m W (n+1) l j) p := by
  rw [dist_eq_norm,dynamics_diff s a b,norm_mul,dist_eq_norm]

public lemma X_ne (s : c ∈ M) (a : Angles m h W)
    (b : p ∈ body c) (n l j : ℕ) : X c m W n l j ≠ p :=
  path_ne s (a.unit j) (pow_pos ratio_pos _) b

public lemma X_limit (u : 0 < m)
    (a : Tendsto (path c (W j)) (𝓝[>] 0) (𝓝 p)) (l : ℕ) :
    Tendsto (fun n ↦ X c m W n l j) atTop (𝓝 p) :=
  a.comp (time_limit.comp (index_limit u l))

end Packing

end
end MandelbrotArea.Periods.Renorm
