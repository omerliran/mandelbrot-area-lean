module

public import MandelbrotArea.RamifiedNear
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
# A center of different period near the first obstruction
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

public theorem local_score_bound (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
      InfiniteReturns c → Slow c z n A B → Stops c z n H →
      Free H n (ε*dist c (central H).val) → score c H ≤ W := by
  let δ := min ε (1/2)
  have r : 0 < δ := lt_min v (by norm_num)
  obtain ⟨L,l,w⟩ := small_scale r
  obtain ⟨W,p,k⟩ := shifted α β l
  refine ⟨(max W (max Double.cost (gapCost 4096)/δ))^2,by positivity,?_⟩
  intro c z n H s h t o
  let a := (central H).val
  have j := (period_pos H).trans_le t.le
  have m : 0 < dist c a := center_dist_pos s.exceptional_mem.2 _
  have i : dist c a = reach c z n := t.dist_eq
  have u := mul_pos r m
  have v : δ * dist c a ≤ 1 := by
    apply (mul_le_mul (show δ ≤ 1/2 from min_le_right _ _) (t.small s h.1)
      m.le (by norm_num)).trans
    norm_num
  have free : Free H n (δ * dist c a) := fun G x ↦
    (mul_le_mul_of_nonneg_right (min_le_left _ _) m.le).trans (o G x)
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
  rcases lt_or_ge n (2*period H) with b|b
  · rcases lt_or_ge (gapCost 4096) (δ * dist c a * jac H) with high|low
    · obtain ⟨d,g⟩ := segment (dist_pos.mp m) l
      obtain ⟨g',g₁,g₂,g₃,g₄⟩ := k s g j h i.le
      obtain ⟨F,q,b,u,x,h₀,e⟩ := t.branch u v b free high (w _ _ _ g) g.nz g₁ g₂ g₃
      apply le_trans _ (le_max_left _ _)
      rw [jac,x,Nat.add_sub_cancel]
      exact g₄ u h₀ e
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀' r).mpr
    rw [← mul_assoc]
    exact low.trans (le_max_right _ _)
  have y : Double.Spaced H (δ * dist c a) := by
    intro G x
    apply free
    have f := period_pos H
    unfold Double.Adjacent at x
    unfold Different
    omega
  apply le_trans _ (le_max_right _ _)
  apply (le_div_iff₀' r).mpr
  rw [← mul_assoc]
  exact (y.bound u).trans (le_max_left _ _)

public theorem rival (s : InfiniteReturns c) (k : ¬Ample c)
    (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, ‖z‖ < δ → Slow c z n A B → Stops c z n H →
      ∃ G : ↑components, Different H G n ∧
        dist (central G).val (central H).val < ε*dist c (central H).val := by
  obtain ⟨W,p,y⟩ := local_score_bound α β v
  have t : {H | score c H ≤ W}.Finite := not_infinite.mp (fun h ↦ k (infinite_scores p h))
  obtain ⟨δ,r,h⟩ := excludes s t
  refine ⟨δ,r,?_⟩
  intro n z H w m q
  by_contra! e
  exact h ((period_pos H).trans_le q.le) m.1 w q (y s m q e)

public theorem avoid (s : InfiniteReturns c) {T : Set ↑components} (t : T.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, (quad c)^[n] z = 0 → ‖z‖ < δ →
      Stops c z n H → ∀ G : ↑components,
      dist (central G).val (central H).val < δ*dist c (central H).val → G ∉ T := by
  let d := infDist c Mᶜ
  have q : ∀ᶠ x in 𝓝 d, ∀ H ∈ T, x < dist c (central H).val :=
    (eventually_all_finite t).mpr fun H _ ↦ eventually_lt_nhds (beyond s.exceptional_mem.2 H)
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨δ,l,o⟩ := uniform_reach (half_pos p)
  refine ⟨min δ (r/8),lt_min l (by positivity),?_⟩
  intro n z H e v w G m b
  have y : dist (reach c z n) d < r/2 :=
    o s.exceptional_mem ((period_pos _).trans_le w.le) e (lt_min_iff.mp v).1
  rw [Real.dist_eq,abs_lt,← w.dist_eq] at y
  have u : d+3*r/4 ∈ ball d r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [p]
  have x := m.trans_le (mul_le_mul (min_le_right _ _) (w.small s e) dist_nonneg
    (by positivity))
  rw [dist_comm] at x
  linarith only [x,y.2,k u G b,dist_triangle c (central H).val (central G).val]

public theorem two (s : InfiniteReturns c) (k : ¬Ample c)
    (α : 0 < A) (β : 1 ≤ B) (v : 0 < ε) {T : Set ↑components} (t : T.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, ‖z‖ < δ → Slow c z n A B → Stops c z n H →
      H ∉ T ∧ ∃ G : ↑components, G ∉ T ∧ Different H G n ∧
        dist (central G).val (central H).val < ε*dist c (central H).val := by
  obtain ⟨d,p,m⟩ := avoid s t
  obtain ⟨δ,r,h⟩ := rival s k α β (lt_min v p)
  refine ⟨min δ d,lt_min r p,?_⟩
  intro n z H w u q
  obtain ⟨w₁,w₂⟩ := lt_min_iff.mp w
  have y := m u.1 w₂ q
  obtain ⟨G,x,l⟩ := h w₁ u q
  exact ⟨y H (by rw [dist_self]; exact mul_pos p (center_dist_pos s.exceptional_mem.2 _)),
    G,y G (l.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)),x,
    l.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)⟩

end
end MandelbrotArea.Periods.Ramified
