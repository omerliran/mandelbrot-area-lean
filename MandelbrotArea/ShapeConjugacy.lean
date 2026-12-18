module

public import MandelbrotArea.ShapeLayers
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Conjugating the return maps by parameter-dependent dynamical scales
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

namespace Shape
variable {h F : ℂ → ℂ} {d ε T : ℝ} {G : ↑components}

@[expose] public def scale (H : ↑components) (x : ℂ) := dyn x (period H-1)

@[expose] public def scaledMap (H : ↑components) (x : ℂ) (k : ℕ) (y : ℂ) :=
  phase H x ((quad x)^[period H*k] (y / scale H x))

public lemma iterate_analytic (H : ↑components) (q : scale H x ≠ 0) (k : ℕ) (z : ℂ) :
    AnalyticAt ℂ (scaledMap H x k) z :=
  analyticAt_const.mul ((iterate_entire x (period H*k) _ (mem_univ _)).comp
    (analyticAt_id.div analyticAt_const q))

public lemma iterate_deriv (H : ↑components) (q : scale H x ≠ 0) (k : ℕ) (z : ℂ) :
    deriv (scaledMap H x k) z = mulAt x (z/scale H x) (period H*k) := by
  have d := (state x (z/scale H x) (period H*k)).2.comp z
    ((hasDerivAt_id' z).div_const (scale H x))
  refine ((d.const_mul (scale H x)).congr_deriv ?_).deriv
  unfold mulAt
  field_simp

public lemma iterate_phase (q : scale H x ≠ 0) (z : ℂ) (k : ℕ) :
    scaledMap H x k (phase H x z) = phase H x ((quad x)^[period H*k] z) := by
  have e : phase H x z / scale H x = z := mul_div_cancel_left₀ _ q
  rw [scaledMap,e]

public lemma iterate_sample (q : scale H x ≠ 0) (k j : ℕ) :
    scaledMap H x k (sample H j x) = sample H (k+j) x := by
  rw [sample,iterate_phase q,sample,mul_add,iterate_add_apply]

public lemma Blocks.accuracy (b : Blocks H k L ε) (t : ‖project H x‖ ≤ L)
    (u : ‖y‖ ≤ L) (l : j ≤ k) :
    ‖scaledMap H x j y - (quad (project H x))^[j] y‖ ≤ ε := by
  have g : phase H x (y / scale H x) = y := mul_div_cancel₀ _ (b.regular _ t)
  have a := b.approx _ t (y / scale H x) (by rwa [g]) j l
  rw [g] at a
  exact a

public lemma Blocks.cycle (b : Blocks H k L ε) (t : ‖project H x‖ ≤ L)
    (u : ‖y‖ ≤ L) (p : 0 < k) (e : scaledMap H x k y = y)
    (v : ‖deriv (scaledMap H x k) y‖ < 1)
    (m : ∀ j, 0 < j → j < k → ε < ‖(quad (project H x))^[j] y - y‖) :
    x ∈ layer (period H*k) := by
  have q : scale H x ≠ 0 := b.regular _ t
  have g : phase H x (y / scale H x) = y := mul_div_cancel₀ _ q
  have a : Attracts x (y / scale H x) (period H*k) := by
    rw [iterate_deriv H q] at v
    exact ⟨Nat.mul_pos (period_pos H) p,mul_left_cancel₀ q (e.trans g.symm),
      _,(state _ _ _).2,v⟩
  refine mem_layer.mpr ⟨mem_test.mpr ⟨_,a⟩,?_⟩
  intro i l w
  obtain ⟨z,h⟩ := mem_test.mp w
  exact b.exclude t (y:=y/scale H x) (by rwa [g]) (by rwa [g]) h.pos l (h.fixes a)

end Shape

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
