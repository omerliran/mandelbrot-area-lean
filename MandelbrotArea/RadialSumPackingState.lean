module

public import MandelbrotArea.RadialSumPackingDynamics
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
# The multiplier controls late secants on every ray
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

/-- A repelling point and a cyclic packet of rays landing there. -/
public structure State (m h : ℕ) (W : ℕ → ℂ) (c p : ℂ) : Prop extends Angles m h W where
  positive : 0 < m
  mem : c ∈ M
  fixed : point c p m = p
  repelling : 1 < ‖mulAt c p m‖
  limit : ∀ j, Tendsto (path c (W j)) (𝓝[>] 0) (𝓝 p)

public lemma state_at (D₀ : Family m f g F) (u : Rays m h W f g) (a : x ∈ ball (0:ℂ) 1) :
    State m h W (f x) (g x) :=
  ⟨u.toAngles,D₀.pos,D₀.connected _ a,D₀.cycle _ a,
    by rw [D₀.multiplier _ a]; exact D₀.repels _ a,u.at_point a⟩

namespace State

variable (A : State m h W c p)
include A

public lemma filled : p ∈ body c := periodic_body A.mem A.positive A.fixed

public lemma scale_pos : 0 < ‖mulAt c p m‖ := zero_lt_one.trans A.repelling

public lemma dist_pos (n l j : ℕ) : 0 < dist (X c m W n l j) p :=
  _root_.dist_pos.mpr (X_ne A.mem A.toAngles A.filled _ _ _)

public lemma secant_limit (l j : ℕ) :
    Tendsto (fun n ↦ secant c (X c m W (n+1) l j) p m) atTop (𝓝 (mulAt c p m)) := by
  have e := (X_limit A.positive (A.limit j) l).comp (tendsto_add_atTop_nat 1)
  have t : Tendsto (fun n ↦ (c,X c m W (n+1) l j,p)) atTop (𝓝 (c,p,p)) :=
    tendsto_const_nhds.prodMk_nhds (e.prodMk_nhds tendsto_const_nhds)
  have y := ((continuous_secant m).tendsto _).comp t
  simp only [comp_def,secant_diag] at y
  exact y

public lemma bounds :
    ∀ᶠ n in atTop, Clear W h n ∧ ∀ e ∈ row m h,
      dist (X c m W n e.1 e.2) p ≤ 1 ∧
      ‖secant c (X c m W (n+1) e.1 e.2) p m‖ ≤ ‖mulAt c p m‖^2 := by
  refine (clear_late A.toAngles).and ((eventually_all_finset _).mpr fun e _ ↦ ?_)
  have y := Metric.tendsto_nhds.mp (X_limit A.positive (A.limit e.2) e.1) 1 one_pos
  have d := (A.secant_limit e.1 e.2).norm.eventually_lt_const
    (show ‖mulAt c p m‖ < ‖mulAt c p m‖^2 by nlinarith [A.repelling])
  filter_upwards [y,d] with n b q
  exact ⟨b.le,q.le⟩

end State

end Packing

end
end MandelbrotArea.Periods.Renorm
