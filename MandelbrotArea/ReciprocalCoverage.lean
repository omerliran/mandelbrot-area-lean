module

public import MandelbrotArea.ReciprocalTest
public import MandelbrotArea.PushRingLevels
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage from real square sums or controlled variation of phase
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits Renorm.RealBounds Renorm.Recurrence

@[expose] public def Check (c : ℂ) (n : ℕ) :=
  signedSum c n ≠ 0 ∧ ∃ R A : ℝ, Isolated c n R ∧ 0 ≤ A ∧ Sector c n A ∧
    A*‖critical n c‖^2 * fourth c n < R^2

public theorem Check.pass (h : Check c n) (e : critical n c ≠ 0) : Return.Pass c n := by
  obtain ⟨b,R,A,y,u,s,t⟩ := h
  exact sector_test y u s b e t

public theorem coverage (h : InfiniteReturns c) (p : 0 < L)
    (s : ∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ L ∧ Check c n) : Ample c :=
  Return.from_returns p (s.mono fun n t ↦ ⟨t.2.pass (h.no_center n),t.1⟩)

variable {t : ℝ} {q : ℕ}

public lemma real_check (h : Isolated t n R) (b : signedSum t n ≠ 0)
    (u : ‖critical n t‖^2 * fourth t n < R^2) : Check t n :=
  ⟨b,R,1,h,zero_le_one,real_sector t _,by rwa [one_mul]⟩

/-- At real levels R may be the distance to the nearest earlier image.
The parameter derivative and the fourth powers use signed prefix sums. -/
@[expose] public def Strong (t : ℝ) (n : ℕ) :=
  signedSum t n ≠ 0 ∧ ∃ R : ℝ, Isolated t n R ∧ ‖critical n t‖^2 * fourth t n < R^2

public lemma of_clearance (p : 0 < B) (u : clearance t n B)
    (e : 2*‖critical n t‖ ≤ B) (b : signedSum t n ≠ 0)
    (v : 4*‖critical n t‖^2 * fourth t n < B^2) : Strong t n :=
  ⟨b,B/2,(deep p u e).toIsolated,by linarith only [v]⟩

public theorem real_levels (h : ∃ᶠ n in atTop, HasLevel t (n+1) ∧ Strong t n) :
    InfiniteReturns t ∧ (t:ℂ) ∈ exceptional ∧ Ample t := by
  have a : UnboundedLevels t := by
    apply frequently_atTop.mpr
    intro j
    obtain ⟨n,y,b,_⟩ := frequently_atTop.mp h j
    exact ⟨n+1,by omega,b⟩
  refine ⟨a.infinite,a.infinite.exceptional_mem,coverage a.infinite
    (by norm_num : (0:ℝ) < 172/3) ?_⟩
  apply h.mono
  rintro n ⟨g,b,R,d,y⟩
  exact ⟨(show Row t (n+1) from ⟨a,Or.inr g⟩).multiplier.2.le,real_check d b y⟩

public theorem failure (f : ¬Ample t) :
    ∀ᶠ n in atTop, HasLevel t (n+1) → signedSum t n ≠ 0 →
      ∀ R, Isolated t n R → R^2 ≤ ‖critical n t‖^2 * fourth t n := by
  have y := not_frequently.mp (fun h ↦ f (real_levels (t:=t) h).2.2)
  filter_upwards [y] with n x g b R d
  exact le_of_not_gt fun v ↦ x ⟨g,b,R,d,v⟩

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
