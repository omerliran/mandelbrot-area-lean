module

public import MandelbrotArea.RamifiedFiniteGap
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
# Bounded excess above twice the period forces a shorter center or coverage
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

variable {N : ℕ}

public theorem bounded_excess (s : InfiniteReturns c) (α : 0 < A) (β : 1 ≤ B)
    (d : 0 < ε) (N : ℕ) :
    ∃ W r : ℝ, 0 < W ∧ 0 < r ∧ ∀ {n : ℕ} {z H},
      ‖z‖ < r → Slow c z n A B → Stops c z n H → n ≤ 2*period H + N →
      clear (central H).val (ε*dist c (central H).val) (period H-1) → score c H ≤ W := by
  obtain ⟨η,h⟩ := initial s N
  obtain ⟨L,l,w⟩ := Patch.wait
  let K := max L (4*(256*L+2)/η)
  let δ := min ε (1/2)
  have p := h.pos
  have t : 0 < δ := lt_min d (by norm_num)
  have k : L ≤ K := le_max_left _ _
  have u : 4*(256*L+2) ≤ η*K := (div_le_iff₀' p).mp (le_max_right _ _)
  have x : δ ≤ 1/2 := min_le_right _ _
  have y : η*δ/16 ≤ δ := by linarith only [t,mul_le_mul_of_nonneg_right h.small t.le]
  obtain ⟨W,_,a,_,v⟩ := force_patch α β (l.trans k)
    (by positivity : 0 < η*δ/16) (y.trans x)
  obtain ⟨r,b,g⟩ := gap_near s d p
  refine ⟨W^2,r,sq_pos_of_pos a,b,?_⟩
  intro n z H o m q f j
  have D := dist_nonneg (x := c) (y := (central H).val)
  have t₀ : δ * dist c (central H).val ≤ 1 :=
    (mul_le_mul x (q.small s m.1) D (by norm_num)).trans (by norm_num)
  have t₁ : clear (central H).val (δ * dist c (central H).val) (period H-1) :=
    fun _ i ↦ j _ (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) D) i)
  have t₂ : clear (central H).val (η*δ/16 * dist c (central H).val) (period H-1) :=
    fun _ i ↦ t₁ _ (ball_subset_ball (mul_le_mul_of_nonneg_right y D) i)
  apply pow_le_pow_left₀ (mul_nonneg D (jac_pos _).le)
  by_contra! j'
  obtain ⟨p₀,d₀⟩ := g m.1 o q j
  obtain ⟨x',q',b',f',i,e,_,v'⟩ := v s m q t₂ j'
  rw [e,Nat.add_sub_cancel] at t₁
  have z₀ := w v' h d₀ (by linarith only [p,mul_le_mul_of_nonneg_left t₀ p.le])
    (by omega) (size_center _) t₀ (by exact le_of_eq (by ring)) t₁ k u
  omega

public theorem shorter (s : InfiniteReturns c) (k : ¬Ample c)
    (α : 0 < A) (β : 1 ≤ B) (d : 0 < ε) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z H}, ‖z‖ < r → Slow c z n A B → Stops c z n H →
      n ≤ 2*period H + N → ∃ G : ↑components, period G < period H ∧
        dist (central G).val (central H).val < ε * dist c (central H).val := by
  obtain ⟨W,r,p,b,g⟩ := bounded_excess s α β d N
  have t : {H | score c H ≤ W}.Finite := not_infinite.mp (fun h ↦ k (infinite_scores p h))
  obtain ⟨δ,l,h⟩ := excludes s t
  refine ⟨min r δ,lt_min b l,?_⟩
  intro n z H w u q i
  obtain ⟨w₁,w₂⟩ := lt_min_iff.mp w
  by_contra! x
  apply h ((period_pos H).trans_le q.le) u.1 w₂ q
  refine g w₁ u q i ?_
  intro a m j l y
  obtain ⟨G,rfl,f⟩ := LocalSize.hit y
  have := Nat.le_of_dvd (Nat.succ_pos _) f
  exact (mem_ball.mp m).not_ge (x G (by omega))

end
end MandelbrotArea.Periods.Ramified
