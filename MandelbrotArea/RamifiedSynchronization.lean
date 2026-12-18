module

public import MandelbrotArea.RamifiedLateChange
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
# Synchronization of the radii of all fixed positive iterates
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

public theorem change_test (j : ℕ) (d : 0 < ε) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ ∀ {c z : ℂ} {n : ℕ}, InfiniteReturns c → j < n →
      (quad c)^[n] z = 0 → ‖z‖ < b → radius c z n 1 ≤ (1+δ)*reach c z n →
      radius c z n j ≤ (1+ε)*reach c z n := by
  induction j generalizing ε with
  | zero =>
    refine ⟨1,1,one_pos,one_pos,?_⟩
    intro c z n s h y _ _
    rw [radius_zero]
    exact le_mul_of_one_le_left (positive s h y).le (by linarith only [d])
  | succ j ih =>
    rcases j.eq_zero_or_pos with rfl|v
    · exact ⟨ε,1,d,one_pos,fun _ _ _ _ w ↦ w⟩
    let a := min 1 (ε/4)
    have a' : 0 < a := lt_min one_pos (by positivity)
    obtain ⟨δ,b,t,w,k⟩ := late_change v a'
    obtain ⟨r,q,l,y,g⟩ := ih (lt_min t a')
    refine ⟨r,min b q,l,lt_min w y,?_⟩
    intro c z n s m e f u
    obtain ⟨f₀,f₁⟩ := lt_min_iff.mp f
    have p := positive s (by omega : 0 < n) e
    have h := g s (by omega) e f₁ u
    have h' := h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (min_le_left _ _) _) p.le)
    apply (k s m e f₀ h').trans
    apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+a)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ p.le
    apply (mul_le_mul_of_nonneg_left (add_le_add_right (min_le_right _ _) _)
      (by positivity : 0 ≤ 1+a)).trans
    have h₀ : a ≤ 1 := min_le_left _ _
    have h₁ : a ≤ ε/4 := min_le_right _ _
    linarith only [h₁,a',mul_le_mul_of_nonneg_left h₀ a'.le]

/-- Small preimages of bounded derivative have nearly identical radii over
any fixed initial orbit segment if coverage fails. -/
public theorem synchronized (s : InfiniteReturns c) (k : ¬Ample c) (j : ℕ)
    (α : 0 < A) (d : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {z}, j < n → (quad c)^[n] z = 0 → ‖z‖ < b →
      ‖mulAt c z n‖ ≤ A → radius c z n j ≤ (1+ε)*reach c z n := by
  rcases j.eq_zero_or_pos with rfl|y
  · refine ⟨1,one_pos,?_⟩
    intro n z h e _ _
    rw [radius_zero]
    exact le_mul_of_one_le_left (positive s h e).le (by linarith only [d])
  obtain ⟨δ,b,r,p,m⟩ := change_test j d
  obtain ⟨u,t,v⟩ := first_change s k α r
  refine ⟨min b u,lt_min p t,?_⟩
  intro n z h e w l
  obtain ⟨w₀,w₁⟩ := lt_min_iff.mp w
  exact m s h e w₀ (v (by omega) w₁ e l)

public theorem from_change (s : InfiniteReturns c) (j : ℕ) (α : 0 < A) (d : 0 < ε)
    (h : ∀ b : ℝ, 0 < b → ∃ n z, j < n ∧ (quad c)^[n] z = 0 ∧ ‖z‖ < b ∧
      ‖mulAt c z n‖ ≤ A ∧ (1+ε)*reach c z n < radius c z n j) :
    Ample c := by
  by_contra k
  obtain ⟨b,p,t⟩ := synchronized s k j α d
  obtain ⟨n,z,i,e,a,m,v⟩ := h b p
  exact v.not_ge (t i e a m)

public theorem next_stop (s : InfiniteReturns c) (k : ¬Ample c) (N : ℕ)
    (α : 0 < A) (d : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {n : ℕ} {z H}, (quad c)^[n] z = 0 → ‖z‖ < b →
      ‖mulAt c z n‖ ≤ A → Stops c z n H → n ≤ period H + N →
      ∃ G : ↑components, Stops c ((quad c)^[n-period H+1] z) (period H-1) G ∧
        period G < period H ∧
        dist c (central H).val < dist c (central G).val ∧
        dist c (central G).val ≤ (1+ε)*dist c (central H).val := by
  obtain ⟨b,t,r⟩ := synchronized s k (N+1) α d
  obtain ⟨u,p,o⟩ := excludes s (finite (N+1))
  refine ⟨min b u,lt_min t p,?_⟩
  intro n z H e l a h f
  obtain ⟨l₀,l₁⟩ := lt_min_iff.mp l
  have j := h.le
  have q : N+1 < period H := lt_of_not_ge fun w ↦ o ((period_pos H).trans_le j) e l₁ h w
  have g : n-(n-period H+1) = period H-1 := by omega
  have w := remains e (by omega : n-period H+1 ≤ n)
  rw [g] at w
  obtain ⟨G,m⟩ := stops s (by omega : 0 < period H-1) w
  have v : dist c (central G).val = radius c z n (n-period H+1) := by
    rw [radius,g,m.dist_eq]
  refine ⟨G,m,lt_of_le_of_lt m.le (by omega),?_⟩
  rw [h.dist_eq,v]
  exact ⟨h.jump (by omega),(monotone_radius e s.exceptional_mem.2
    (by omega : n-period H+1 ≤ N+1) (by omega)).trans (r (by omega) e l₀ a)⟩

public theorem radius_ratio {ι : Type*} {l : Filter ι} {Z : ι → ℂ} {N : ι → ℕ}
    (s : InfiniteReturns c) (k : ¬Ample c) (j : ℕ) (α : 0 < A)
    (v : Tendsto Z l (𝓝 0))
    (m : ∀ᶠ i in l, j < N i ∧ (quad c)^[N i] (Z i) = 0 ∧ ‖mulAt c (Z i) (N i)‖ ≤ A) :
    Tendsto (fun i ↦ radius c (Z i) (N i) j / reach c (Z i) (N i)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε p ↦ ?_
  obtain ⟨b,d,g⟩ := synchronized s k j α (half_pos p)
  filter_upwards [m,v.eventually (ball_mem_nhds 0 d)] with i q r
  have t := positive s (by omega : 0 < N i) q.2.1
  have h := monotone_radius q.2.1 s.exceptional_mem.2 (Nat.zero_le j) q.1
  rw [radius_zero] at h
  have h₀ := (one_le_div t).mpr h
  have h₁ := (div_le_iff₀ t).mpr (g q.1 q.2.1 (mem_ball_zero_iff.mp r) q.2.2)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h₀)]
  linarith only [h₁,p]

end
end MandelbrotArea.Periods.Ramified
