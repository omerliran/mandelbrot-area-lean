module

public import MandelbrotArea.RamifiedGeometry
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
# The first obstruction cannot be isolated from shorter centers through double depth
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

variable {δ : ℝ}

public theorem force_patch (α : 0 < A) (β : 1 ≤ B) (k : 1 ≤ K)
    (d : 0 < δ) (u : δ ≤ 1/2) :
    ∃ W L : ℝ, 0 < W ∧ 1 ≤ L ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
      InfiniteReturns c → Slow c z n A B → Stops c z n H →
      clear (central H).val (δ*dist c (central H).val) (period H-1) →
      W < dist c (central H).val * jac H →
      ∃ x q b f, n = q+1+b ∧ period H = q+1 ∧
        dist c (central H).val = L * dist x (central H).val ∧
        Patch (central H).val x q b (δ*dist c (central H).val) K f := by
  let ε := 1/(32*((2/δ+1)+1))
  have e : 0 < ε := by unfold ε; positivity
  have e' : ε ≤ 1/2 := by
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [show 0 < 2/δ by positivity]
  let T := 10^98*(10^121*(256*K+2)^2/ε)
  have o : 0 < T := by have := one_pos.trans_le k; unfold T; positivity
  obtain ⟨L,l,m⟩ := select_scale d o
  obtain ⟨A',B',a',b',g⟩ := observations α β l
  have l₀ := one_pos.trans_le l
  obtain ⟨W,p,h⟩ := force k (by positivity : 0 ≤ 2*L) a' b' e e'
  refine ⟨max W (gapCost 4096/δ),L,lt_of_lt_of_le p (le_max_left _ _),l,?_⟩
  intro c z n H s h₀ t w j
  let a := (central H).val
  have d₀ : 0 < dist c a := center_dist_pos s.exceptional_mem.2 _
  obtain ⟨v,D⟩ := max_lt_iff.mp j
  rw [div_lt_iff₀' d,← mul_assoc] at D
  obtain ⟨r,seg⟩ := segment (dist_pos.mp d₀) l
  have z₀ := norm_pos_iff.mpr seg.nz
  have j' : dist (a+r) a = ‖r‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have m₀ := m (x := a+r) (by rwa [j']) (c := c) (by rw [j']; exact seg.length)
  rw [j'] at m₀
  obtain ⟨m₁,m₂,m₃⟩ := m₀
  have r₀ : δ * dist c a ≤ 1 := by
    exact (mul_le_mul u (t.small s h₀.1) d₀.le (by norm_num)).trans (by norm_num)
  obtain ⟨q,b,f,i,o₀,f₀,f₁⟩ := g s seg h₀ t rfl m₁ r₀ w
  refine ⟨a+r,q,b,f,i,o₀,by rw [j']; exact seg.length,f₀,by rwa [j'],by rwa [j'],by rwa [j'],?_⟩
  have v₀ := before H (Dirichlet.center_in H)
  rw [o₀,Nat.add_sub_cancel] at v₀
  rw [jac,o₀,Nat.add_sub_cancel] at v D
  intro y y₀
  rw [j'] at y₀
  obtain ⟨z',w',a₀,h'⟩ := f₁ y y₀
  obtain ⟨u₁,u₂,u₃,u₄⟩ := m₃ y y₀
  have y₁ : dist y a < δ*dist c a/2 := by
    linarith only [dist_triangle y (a+r) a,j',mem_ball.mp y₀,m₁,z₀]
  have y₂ := exclude_low d s.exceptional_mem.2 d₀ f₀.free y₁
  exact ⟨z',w',a₀,h s.exceptional_mem.2 f₀ v₀ D u₁ u₂ u₃ u₄ y₂ a₀ h' v⟩

public theorem short_bound (α : 0 < A) (β : 1 ≤ B) (d : 0 < δ) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c z : ℂ} {n : ℕ} {H : ↑components},
      InfiniteReturns c → Slow c z n A B → Stops c z n H → n ≤ 2*period H →
      clear (central H).val (δ*dist c (central H).val) (period H-1) → score c H ≤ W := by
  obtain ⟨K,k,m⟩ := Patch.delay
  obtain ⟨W,L,p,_,h⟩ := force_patch α β k (lt_min d (by norm_num : (0:ℝ) < 1/2))
    (min_le_right _ _)
  refine ⟨W^2,sq_pos_of_pos p,?_⟩
  intro c z n H s f t v w
  apply pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
  by_contra! u
  obtain ⟨x,q,b,g,r,o,_,l⟩ := h s f t (fun _ i ↦ w _ (ball_subset_ball
    (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg) i)) u
  have := m l
  omega

end
end MandelbrotArea.Periods.Ramified
