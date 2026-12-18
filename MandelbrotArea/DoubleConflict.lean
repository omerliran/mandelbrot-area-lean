module

public import MandelbrotArea.DoubleComparison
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
A large logarithmic derivative contradicts uniqueness

The first logarithm produces two distinct contacts. The derivative
comparison keeps every moving mark away from the linear interpolation
between the critical value and its moving preimage. This gives the
analytic deformation required by the rigidity theorem.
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

namespace Setting
variable (s : Setting a R n g)
include s

public lemma radius (t : 0 < n) : R ≤ 1 := by
  have y := mem_ball_self (x:=a) (by linarith [s.pos] : 0 < 2*R)
  have l : ‖a‖ ≤ 2 := (Transverse.Post.of_center (s.at_center s.base y)
    (s.free a y)).bounded 0 (Nat.zero_le _)
  by_contra! d
  have e : (0:ℂ) ∈ ball a (2*R) := by rw [mem_ball,dist_zero_left]; linarith
  exact s.free 0 e 0 t rfl

end Setting

namespace Test
variable (s : Test a R n g f)
include s

variable (mx : LevelLog.Peak f a R z d M) (big : cutoff ≤ M)
include mx big

public lemma fixed (k : LevelLog.Contact f z b) : g b = b :=
  s.on_branch (s.inner (mx.contact_level (threshold.trans big) k).1.1) k.value
    ((half_pos (mx.slope (by linarith only [threshold,big]))).trans_le k.slope)

public lemma path (hn : 0 < n) (k : LevelLog.Contact f z b) :
    Rigidity.Path b (160/‖deriv f z‖) n g := by
  have m := threshold.trans big
  have o := mx.slope (by linarith)
  have e := s.fixed mx big k
  have v : 160/‖deriv f z‖ ≤ 1 := by
    have a' : d ≤ R := mx.depth.trans_le (sub_le_self _ dist_nonneg)
    rw [show 160/‖deriv f z‖ = 2*(80/‖deriv f z‖) by ring]
    linarith only [s.radius hn,a',mx.room m]
  have j : ball b (160/‖deriv f z‖) ⊆ ball a (2*R) := by
    refine ball_subset_closedBall.trans ((closedBall_subset_closedBall ?_).trans
      (((mx.fits m k).trans mx.sub).trans s.inner))
    rw [show 320/‖deriv f z‖ = 2*(160/‖deriv f z‖) by ring]
    linarith only [show 0 < 160/‖deriv f z‖ by positivity]
  refine ⟨by positivity,v,e,fun x hx ↦ s.free x (j hx),
    ⟨s.pull.ana.mono j,fun x hx ↦ s.pull.ends x (j hx)⟩,?_⟩
  rintro (_|i) l t x hx
  · omega
  obtain ⟨h,w⟩ := s.mark (show i < n from t)
  have H := mx.small m k (w.ana.mono s.inner)
    ((s.level_iff t w (s.inner (mx.contact_level m k).1.1)).mpr e)
    (s.controlled mx big t w) hx
  have p : 0 < ‖g x - Rigidity.point g (i+1) x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (marks_apart s.free s.pull l t x (j hx)))
  rw [← w.trace x (j hx),norm_mul]
  linarith only [mul_lt_mul_of_pos_left H p]

public theorem conflict : False := by
  have m := threshold.trans big
  obtain ⟨b,c,k,v,r⟩ := mx.contacts m
  apply r
  rcases n.eq_zero_or_pos with hn|hn
  · subst n
    have p : g b = 0 := s.pull.ends _ (s.inner (mx.contact_level m k).1.1)
    have q : g c = 0 := s.pull.ends _ (s.inner (mx.contact_level m v).1.1)
    rw [← s.fixed mx big k,← s.fixed mx big v,p,q]
  · exact (s.path mx big hn k).unique (LevelLog.Peak.away k v) (s.fixed mx big v)

omit mx big in
public theorem bound : 2*R*‖centerDerivative a n‖ ≤ 4*cutoff := by
  obtain ⟨z,d,M,v⟩ := LevelLog.peak (s.ana.mono s.inner) s.pos s.starts
  have y : M < cutoff := lt_of_not_ge (s.conflict v)
  have b := mem_closedBall_self (x:=a) s.pos.le
  have h := v.top _ ⟨b,s.starts⟩
  rw [dist_self,sub_zero] at h
  rw [s.jacobian (s.inner b) s.base]
  linarith only [h,y]

end Test

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
