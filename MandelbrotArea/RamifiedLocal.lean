module

public import MandelbrotArea.RamifiedScore
public import MandelbrotArea.RamifiedExclusion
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
# Continuing the final part at a center when shorter centers are absent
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

@[expose] public def Different (H G : ↑components) (n : ℕ) :=
  period G < period H ∨ (period G = 2*period H ∧ period G ≤ n)

@[expose] public def Free (H : ↑components) (n : ℕ) (R : ℝ) :=
  ∀ G : ↑components, Different H G n → R ≤ dist (central G).val (central H).val

public lemma Free.clear (h : Free H n R) : clear (central H) R (period H-1) := by
  intro x m i q w
  obtain ⟨G,rfl,k⟩ := LocalSize.hit w
  have l := Nat.le_of_dvd (Nat.succ_pos i) k
  exact (mem_ball.mp m).not_ge (h G (.inl (by omega)))

public lemma window_factor (R : ℝ) :
    Marked.windowRadius R = Marked.windowRadius 1 * R := by
  unfold Marked.windowRadius Marked.innerRadius
  ring

public theorem Free.local_branch (h : Free H (q+1+b) R) (p : 0 < R) (v : R ≤ 1)
    (high : gapCost 4096 < R * jac H) (t : period H = q+1) (k : b < period H) (y : r ≤ Marked.windowRadius R) :
    ∃ g, Pull (central H) R q g ∧ Single (central H) r q b g := by
  have d : q = period H-1 := by omega
  obtain ⟨g,w,e⟩ := moving h.clear d.le (z := (central H).val)
    (by rw [← critical_eq,d]; exact (central_hit H).hit) p
  have u : Marked.Based (central H) R q g := ⟨p,v,w,e⟩
  have l : ball (central H).val r ⊆ ball (central H).val (Marked.windowRadius R) :=
    ball_subset_ball y
  have m := l.trans (Marked.window_sub p)
  refine ⟨g,w,Route.restrict w m,e,?_⟩
  rintro x a (_|i) j b
  · exact ⟨rfl,u.unique (l a) b⟩
  have t₀ : Rigidity.Anchor (central H) R q g :=
    ⟨p,v,by rw [d]; exact h.clear,w,e⟩
  have e₀ := before H (Dirichlet.center_in H)
  rw [jac,← d] at high
  exact (no_longer t₀ (by rwa [d]) high (l a) (by omega) b).elim

public lemma agree (h : Pull c R q f) (k : Pull a r q g) (e : f a = g a)
    (m : a ∈ ball c R) (t : y ∈ ball c R) (v : y ∈ ball a r) : f y = g y := by
  have u := ((convex_ball c R).inter (convex_ball a r)).isPreconnected
  have s : ball c R ∩ ball a r ⊆ ball a r := inter_subset_right
  exact Route.identify (β := id) u continuousOn_id (k.ana.continuousOn.mono s)
    (fun _ l ↦ l.1) h (fun _ l ↦ k.ends _ (s l)) ⟨m,
      mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp v))⟩ e y ⟨t,v⟩

end
end MandelbrotArea.Periods.Ramified
