module

public import MandelbrotArea.RamifiedLate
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
# Only finitely many centers can have fixed absolute clearance from shorter periods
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

variable {δ η : ℝ} {G : ↑components}

public lemma size_center (H : ↑components) : ‖(central H).val‖ ≤ 2 :=
  (Transverse.Post.of_center (central_hit H).hit
    (central_hit H).earlier).bounded 0 (Nat.zero_le _)

variable {N : ℕ}

public lemma smaller_dist_offset (h : clear (central H).val R (period H-1-N))
    (v : period G+N < period H) : R ≤ dist (central G).val (central H).val := by
  have u := period_pos G
  exact le_of_not_gt (fun t ↦ h _ (mem_ball.mpr t) _ (by omega : period G-1 < period H-1-N)
    (central_hit G).hit)

public lemma finite_gap_offset (p : 0 < R) :
    {H : ↑components | clear (central H).val R (period H-1-N)}.Finite := by
  let A (U : Set ℂ) := {H : ↑components | (central H).val ∈ U ∧
    clear (central H).val R (period H-1-N)}
  have h : (A (closedBall 0 2)).Finite := by
    refine (isCompact_closedBall (0:ℂ) 2).induction_on (p := fun U ↦ (A U).Finite) ?_ ?_ ?_ ?_
    · simp [A]
    · exact fun _ _ i k ↦ k.subset fun _ o ↦ ⟨i o.1,o.2⟩
    · intro X Y u v
      apply (u.union v).subset
      rintro G ⟨l|l,d⟩
      · exact .inl ⟨l,d⟩
      exact .inr ⟨l,d⟩
    intro x _
    refine ⟨ball x (R/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),?_⟩
    rcases (A (ball x (R/2))).eq_empty_or_nonempty with t|⟨G,v,_⟩
    · rw [t]; exact finite_empty
    apply (finite (period G+N)).subset
    rintro H ⟨m,y⟩
    change period H ≤ period G + N
    apply le_of_not_gt
    intro d
    have u := smaller_dist_offset y d
    linarith only [u,dist_triangle_right (central G).val (central H).val x,
      mem_ball.mp v,mem_ball.mp m]
  exact h.subset fun H k ↦ ⟨mem_closedBall_zero_iff.mpr (size_center H),k⟩

public lemma gap_near_offset (s : InfiniteReturns c) (d : 0 < δ) (u : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z H}, (quad c)^[n] z = 0 → ‖z‖ < r →
      Stops c z n H → clear (central H).val (δ*dist c (central H).val) (period H-1-N) →
      N+1 < period H ∧ dist (central H).val c < η := by
  obtain ⟨r,p,w⟩ := excludes s ((finite (N+1)).union (finite_gap_offset (N := N) (mul_pos d u)))
  refine ⟨r,p,?_⟩
  intro n z H e k t v
  have a := w ((period_pos _).trans_le t.le) e k t
  refine ⟨lt_of_not_ge fun h ↦ a (.inl h),?_⟩
  rw [dist_comm]
  exact lt_of_not_ge fun h ↦ a (.inr fun _ y ↦ v _
    (ball_subset_ball (mul_le_mul_of_nonneg_left h d.le) y))

public lemma smaller_dist (h : clear (central H).val R (period H-1))
    (v : period G < period H) : R ≤ dist (central G).val (central H).val :=
  smaller_dist_offset (N := 0) h v

public lemma finite_gap (p : 0 < R) :
    {H : ↑components | clear (central H).val R (period H-1)}.Finite :=
  finite_gap_offset (N := 0) p

public lemma gap_near (s : InfiniteReturns c) (d : 0 < δ) (u : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z H}, (quad c)^[n] z = 0 → ‖z‖ < r →
      Stops c z n H → clear (central H).val (δ*dist c (central H).val) (period H-1) →
      1 < period H ∧ dist (central H).val c < η :=
  gap_near_offset (N := 0) s d u

end
end MandelbrotArea.Periods.Ramified
