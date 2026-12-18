module

public import MandelbrotArea.RimReturnHidden
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# An earlier small point on each stopped inverse orbit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Stop

variable (st : Stop c S n i d g)
include st

public theorem not_hidden (p : 0 < d) (q : ‖critical i c‖ < L) :
    ¬Hidden c i (g 0) L := by
  obtain ⟨v,m,e⟩ := st.hit
  have y := st.chart.critical_value m e
  have z : critical i c ∈ ball 0 (min d L) := by
    apply mem_ball_zero_iff.mpr
    refine lt_min ?_ q
    rw [y]
    exact mem_ball_zero_iff.mp (maps p m)
  rintro ⟨G,h,b,k⟩
  have t : 0 ∈ ball (0:ℂ) (min d L) :=
    mem_ball_self (lt_min p ((norm_nonneg _).trans_lt q))
  have H : EqOn (branch d g) G (ball 0 (min d L)) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((st.analytic p).mono (ball_subset_ball (min_le_left d L)))
      (h.mono (ball_subset_ball (min_le_right d L)))
      (convex_ball _ _).isPreconnected t
    have x : G 0 ∈ g '' disk := ⟨0,origin,b.symm⟩
    have l : 0 ∈ ball (0:ℂ) L := ball_subset_ball (min_le_right d L) t
    filter_upwards [(h _ l).continuousAt.eventually (st.chart.source_open.mem_nhds x),
      isOpen_ball.mem_nhds l] with w a u
    exact (congrArg (branch d g) (k w u).1.symm).trans (st.identify p a)
  exact (k _ (mem_ball_zero_iff.mpr q)).2 ((H z).symm.trans (st.at_hit p))

end Stop

/-- At every sufficiently small scale, the branch hitting c must
have already passed a smaller-modulus point than L. -/
public theorem Missing.early (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < κ) (t : 0 < r) (u : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d S n i g L}, 0 < d → 0 < L → L < δ →
      Stop c S n i d g → ‖critical i c‖ < r*L → κ * L^2 ≤ dist (g 0) c →
      ∃ j < i, ‖(quad c)^[j] (g 0)‖ < L := by
  obtain ⟨δ,q,h⟩ := a.hidden s p t u
  refine ⟨δ,q,?_⟩
  intro d S n i g L y z m st x w
  by_contra! b
  exact st.not_hidden y x (h z m ((st.chart.solves 0 origin).trans st.chart.base) b w)

public theorem Missing.predecessor (a : Missing c) (s : InfiniteReturns c)
    (l : 1 ≤ A) (t : 0 < r) (u : r < 1) (v : 0 ≤ α) (w : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R n τ S i d g L}, Contraction.First c R τ n S →
      R < δ → Stop c S n i d g → i < n → R ≤ d → R ≤ α * ‖critical i c‖ →
      ‖critical i c‖ < r*L → L ≤ A*R → ∃ j < i, ‖(quad c)^[j] (g 0)‖ < L := by
  have H : 0 < stretch α := by unfold stretch;have := sub_pos.mpr w;positivity
  have K := zero_lt_one.trans_le l
  obtain ⟨δ,q,h⟩ := a.early s (show 0 < 1/(stretch α * A^2) by positivity) t u
  refine ⟨δ/A,by positivity,?_⟩
  intro R n τ S i d g L y m st k p z x b
  have T := pos_of_mul_pos_right ((norm_nonneg _).trans_lt x) t.le
  apply h (y.pos.trans_le p) T (b.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ K).mp m)) st x
  calc
    _ ≤ 1/(stretch α * A^2) * (A*R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.le b 2) (by positivity)
    _ = R^2 / stretch α := by field_simp
    _ ≤ _ := (div_le_iff₀ H).mpr (by rw [mul_comm];exact st.separated y p k w z)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
