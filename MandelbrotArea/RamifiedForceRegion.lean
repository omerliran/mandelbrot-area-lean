module

public import MandelbrotArea.RamifiedPartialDelay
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
# A disk of fast suffixes from partial exclusion and a single extension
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

variable {m : ℕ}

public lemma force_rapid (l : 0 ≤ L) (α : 0 < A) (β : 1 ≤ B)
    (e : 0 < ε) (v : ε ≤ 1/2) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c a x z w : ℂ} {m q b : ℕ} {R : ℝ} {f},
      c ∉ attracting → Marked.Based a R q f → clear a R m →
      x ≠ a → 64*dist x a ≤ Marked.windowRadius R → dist c a ≤ L*dist x a →
      ratioCost (10^121*(256*K+2)^2/ε)*dist x a < R →
      Outside x m ε → f x = quad x w → Link x z w q b A B →
      W < dist c a*‖centerDerivative a q‖ → Rapid x w m q b K := by
  have j : 0 < 128 + 2*A*B := by have := one_pos.trans_le β; positivity
  obtain ⟨W,p,t⟩ := last_bound l j
  refine ⟨W,p,?_⟩
  intro c a x z w m q b R f s h u d y i r o a' g w'
  have n := mark_comparable h (mem_ball.mpr
    (by linarith only [y,Marked.window_pos h.pos])) a'
  have a₀ : 128+2*A*B < ‖mulAt x w (q+1)‖ :=
    lt_of_not_ge fun j ↦ w'.not_ge (t s h.pos h.width h.pull h.base d y i a' n j)
  have j₀ : 0 < 2*A*B := by have := one_pos.trans_le β; positivity
  refine ⟨g.nz,g.endpt,by linarith only [a₀,j₀],partial_earlier h u e v y r o a',?_⟩
  by_contra! m'
  linarith only [g.charge m',a₀]

variable {δ : ℝ}

public theorem force_region (α : 0 < A) (β : 1 ≤ B) (k : 1 ≤ K)
    (d : 0 < δ) (u : δ ≤ 1/2) :
    ∃ W L : ℝ, 0 < W ∧ 1 ≤ L ∧ ∀ {c z : ℂ} {n m : ℕ} {H : ↑components},
      InfiniteReturns c → Slow c z n A B → Stops c z n H →
      clear (central H).val (δ*dist c (central H).val) m →
      (∃ f, Pull (central H).val (δ*dist c (central H).val) (period H-1) f ∧
        f (central H).val = (central H).val) →
      W < dist c (central H).val * jac H →
      ∃ x q b f, n = q+1+b ∧ period H = q+1 ∧
        dist c (central H).val = L * dist x (central H).val ∧
        Marked.Based (central H).val (δ*dist c (central H).val) q f ∧
        0 < dist x (central H).val ∧ 3*dist x (central H).val ≤ δ*dist c (central H).val/2 ∧
        4*dist x (central H).val ≤ Marked.windowRadius (δ*dist c (central H).val/2) ∧
        ∀ y ∈ ball x (dist x (central H).val/8), ∃ w, f y = quad y w ∧ Rapid y w m q b K := by
  let ε := 1/(32*((2/δ+1)+1))
  have e : 0 < ε := by unfold ε; positivity
  have e' : ε ≤ 1/2 := by
    unfold ε
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [show 0 < 2/δ by positivity]
  let T := ratioCost (10^121*(256*K+2)^2/ε)
  have o : 0 < T := by have := one_pos.trans_le k; exact ratioCost_pos (by positivity)
  obtain ⟨L,l,m⟩ := select_scale d o
  obtain ⟨A',B',a',b',g⟩ := observations_marked α β l
  have l₀ := one_pos.trans_le l
  obtain ⟨W,p,h⟩ := force_rapid (K := K) (by positivity : 0 ≤ 2*L) a' b' e e'
  refine ⟨W,L,p,l,?_⟩
  intro c z n m' H s h₀ t w ext j
  let a := (central H).val
  have d₀ : 0 < dist c a := center_dist_pos s.exceptional_mem.2 _
  obtain ⟨r,seg⟩ := segment (dist_pos.mp d₀) l
  have z₀ := norm_pos_iff.mpr seg.nz
  have j' : dist (a+r) a = ‖r‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have m₀ := m (x := a+r) (by rwa [j']) (c := c) (by rw [j']; exact seg.length)
  rw [j'] at m₀
  obtain ⟨m₁,m₂,m₃⟩ := m₀
  have r₀ : δ * dist c a ≤ 1 := by
    exact (mul_le_mul u (t.small s h₀.1) d₀.le (by norm_num)).trans (by norm_num)
  obtain ⟨q,b,f,i,o₀,f₀,f₁⟩ := g s seg h₀ t rfl m₁ r₀ ext
  refine ⟨a+r,q,b,f,i,o₀,by rw [j']; exact seg.length,f₀,by rwa [j'],by rwa [j'],by rwa [j'],?_⟩
  rw [jac,o₀,Nat.add_sub_cancel] at j
  intro y y₀
  rw [j'] at y₀
  obtain ⟨z',w',a₀,h'⟩ := f₁ y y₀
  obtain ⟨u₁,u₂,u₃,u₄⟩ := m₃ y y₀
  have y₁ : dist y a < δ*dist c a/2 := by
    linarith only [dist_triangle y (a+r) a,j',mem_ball.mp y₀,m₁,z₀]
  have y₂ := exclude_low d s.exceptional_mem.2 d₀ w y₁
  exact ⟨w',a₀,h s.exceptional_mem.2 f₀ w u₁ u₂ u₃ u₄ y₂ a₀ h' j⟩

end
end MandelbrotArea.Periods.Ramified
