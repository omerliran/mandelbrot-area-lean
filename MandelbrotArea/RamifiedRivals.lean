module

public import MandelbrotArea.RamifiedOneDouble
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
# Long branches force a shorter rival with a large gap or a doubled period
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

/-- Only a fixed number of levels may have shorter centers on the comparison disk. -/
public theorem offset_extend (s : InfiniteReturns c) (d : 0 < ε) (N : ℕ) :
    ∃ δ r : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < r ∧ ∀ {n : ℕ} {z H},
      ‖z‖ < r → (quad c)^[n] z = 0 → Stops c z n H →
      clear (central H).val (ε*dist c (central H).val) (period H-1-N) →
      ∃ f, Marked.Based (central H).val (δ*dist c (central H).val) (period H-1) f := by
  obtain ⟨η,h⟩ := initial s N
  let δ := min ε (1/2)
  have p := h.pos
  have t : 0 < δ := lt_min d (by norm_num)
  have x : δ ≤ 1/2 := min_le_right _ _
  have y : η*δ/16 ≤ δ := by linarith only [t,mul_le_mul_of_nonneg_right h.small t.le]
  obtain ⟨r,b,g⟩ := gap_near_offset (N := N) s d p
  refine ⟨η*δ/16,r,by positivity,y.trans (min_le_left _ _),b,?_⟩
  intro n z H o m' q j
  have D := dist_nonneg (x := c) (y := (central H).val)
  have t₀ : δ * dist c (central H).val ≤ 1 :=
    (mul_le_mul x (q.small s m') D (by norm_num)).trans (by norm_num)
  have t₁ : clear (central H).val (δ * dist c (central H).val) (period H-1-N) :=
    fun _ i ↦ j _ (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) D) i)
  obtain ⟨p₀,d₀⟩ := g m' o q j
  let m := period H-1-N
  have p₂ : period H-1 = m+N := by unfold m; omega
  have p₃ := center_dist_pos s.exceptional_mem.2 H
  have e : 0 < η*δ/16 * dist c (central H).val := by positivity
  have n₀ : η*δ/16 * dist c (central H).val ≤ η := by
    linarith only [p,mul_le_mul_of_nonneg_left t₀ p.le]
  have n₁ : 16*(η*δ/16 * dist c (central H).val) ≤ η*(δ*dist c (central H).val) :=
    le_of_eq (by ring)
  have z₀ := (central_hit H).hit
  rw [critical_eq,p₂] at z₀
  rw [p₂]
  obtain ⟨f,f₀,f₁⟩ := h.extend le_rfl d₀ (size_center H) e n₀ t₀ n₁ (q := m) t₁
    (mem_ball_self e) (by rw [dist_self]; exact p) z₀
  exact ⟨f,e,n₀.trans h.small,f₀,f₁⟩

public theorem force_double (s : InfiniteReturns c) (k : ¬Ample c) (d : 0 < ε) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z H}, ‖z‖ < r → (quad c)^[n] z = 0 → Stops c z n H →
      clear (central H).val (ε*dist c (central H).val) (period H-1-N) →
      ∃ G : ↑components, period G = 2*period H ∧
        dist (central G).val (central H).val < ε * dist c (central H).val := by
  obtain ⟨δ,r,l,v,b,h⟩ := offset_extend s d N
  have p : 0 < (singleCost/δ)^2 := sq_pos_of_pos (div_pos singleCost_pos l)
  have o : {H | score c H ≤ (singleCost/δ)^2}.Finite :=
    not_infinite.mp (fun g ↦ k (infinite_scores p g))
  obtain ⟨u,i,t⟩ := excludes s o
  refine ⟨min r u,lt_min b i,?_⟩
  intro n z H w e j m
  obtain ⟨w₀,w₁⟩ := lt_min_iff.mp w
  obtain ⟨f,a⟩ := h w₀ e j m
  have y : singleCost/δ ≤ dist c (central H).val * jac H :=
    le_of_not_gt fun d ↦ t ((period_pos _).trans_le j.le) e w₁ j
      (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) d.le 2)
  rw [div_le_iff₀' l,← mul_assoc] at y
  obtain ⟨G,f,r,_⟩ := single_double a y
  rw [Nat.sub_add_cancel (period_pos H)] at f
  exact ⟨G,f,(mem_ball.mp r).trans_le (mul_le_mul_of_nonneg_right v dist_nonneg)⟩

public theorem competing_gap (s : InfiniteReturns c) (k : ¬Ample c)
    (α : 0 < A) (β : 1 ≤ B) (d : 0 < ε) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ {n : ℕ} {z H}, ‖z‖ < r → Slow c z n A B → Stops c z n H →
      ∃ G : ↑components, (period G + N < period H ∨
        (period G = 2*period H ∧ 2*period H + N < n)) ∧
        dist (central G).val (central H).val < ε * dist c (central H).val := by
  obtain ⟨r,p,h⟩ := much_shorter s k α β d N
  obtain ⟨r',p',h'⟩ := force_double s k d N
  refine ⟨min r r',lt_min p p',?_⟩
  intro n z H w t j
  obtain ⟨a,b⟩ := lt_min_iff.mp w
  rcases le_or_gt n (2*period H + N) with l|l
  · obtain ⟨G,u,v⟩ := h a t j l
    exact ⟨G,.inl u,v⟩
  by_contra! v
  have m : clear (central H).val (ε*dist c (central H).val) (period H-1-N) := by
    intro y b i k' o
    obtain ⟨G,rfl,f⟩ := LocalSize.hit o
    have := Nat.le_of_dvd (Nat.succ_pos i) f
    exact (mem_ball.mp b).not_ge (v G (.inl (by omega)))
  obtain ⟨G,g,u⟩ := h' b t.1 j m
  exact u.not_ge (v G (.inr ⟨g,l⟩))

end
end MandelbrotArea.Periods.Ramified
