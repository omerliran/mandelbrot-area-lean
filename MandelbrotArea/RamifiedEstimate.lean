module

public import MandelbrotArea.RamifiedAnalytic
public import MandelbrotArea.RamifiedEdge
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
# A component estimate through an earlier landing on the critical point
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

public lemma prior (s : NoShort (f 0) b) (w : atStep f g b 0 = 0) :
    ∀ i < b, atStep f g i 0 ≠ 0 := by
  intro i l
  obtain ⟨j,t⟩ : ∃ j, b = j+1+i := ⟨b-i-1,by omega⟩
  apply norm_pos_iff.mp
  apply Backward.nonzero (s.weaken (show j+1 ≤ b by omega))
  unfold atStep at w ⊢
  rwa [← iterate_add_apply,← t]

public lemma before_bound (h : Lift (param a d) g n) (l : b ≤ n)
    (s : NoShort a b) (w : atStep (param a d) g b 0 = 0)
    (k : 1 ≤ K) (e : ∀ x ∈ band, comparable (param a d x) (g x) n K) :
    1 ≤ (1+10^59*K)*‖mulAt a (g 0) b‖ := by
  have r := h.center_comparable l (prior (by rwa [param_zero]) w) e
  rw [param_zero] at r
  exact r.center k s (by simpa only [atStep,param_zero] using w)

public lemma transfer {x y z r M : ℝ} (w : 0 ≤ x) (e : 0 ≤ y) (t : 1 ≤ M*z)
    (d : r^2 = 2*x*y*z^2) (r' : 0 ≤ r) (h : r ≤ A) :
    x*y ≤ (A*M)^2 := by
  have p : 1 ≤ (M*z)^2 := one_le_pow₀ t
  have q : 0 ≤ x*y := by positivity
  calc
    _ ≤ 2*x*y*(M*z)^2 := by nlinarith only [mul_le_mul_of_nonneg_left p q,q]
    _ = r^2*M^2 := by rw [d]; ring
    _ ≤ (A*M)^2 := by rw [mul_pow A]; gcongr

@[expose] public def cost (K A : ℝ) (L : ℝ := 10) :=
  (price (10^60*K/low L) A * (1+10^59*K))^2

public theorem estimate_near (h : Lift (param a d) g (q+1+b)) (t : FirstHit a q)
    (s : NoShort a b) (w : atStep (param a d) g b 0 = 0) (z : 0 ≤ L)
    (ref : c ∉ attracting) (near : ∀ x : ℂ, ‖x‖ = 3 → dist c (param a d x) ≤ L*‖d‖)
    (m : d ≠ 0) (k : 1 ≤ K)
    (e : ∀ x ∈ band, comparable (param a d x) (g x) (q+1+b) K)
    (α : 0 < A) (l : ‖slope (param a d) g (q+1+b) 1‖ ≤ A) :
    ‖d‖*‖centerDerivative a q‖ ≤ cost K A L := by
  have p := before_bound h (by omega : b ≤ q+1+b) s w k e
  have r : mulAt a (g 0) b ≠ 0 := by
    intro y
    rw [y,norm_zero,mul_zero] at p
    norm_num at p
  have v := identity h t.hit w
  have j : deriv (slope (param a d) g (q+1+b)) 0 ≠ 0 := by
    intro o
    rw [o,zero_pow (by decide)] at v
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) m)
      (centerDerivative_ne t.hit t.earlier)) (pow_ne_zero _ r)) v.symm
  have j' := congrArg norm v
  rw [norm_pow,norm_mul,norm_mul,norm_mul,norm_pow,norm_neg,Complex.norm_ofNat] at j'
  have l' := (low_limits z).1
  have k' : 0 < K := by linarith only [k]
  exact transfer (norm_nonneg _) (norm_nonneg _) p j' (norm_nonneg _)
    (via_zero (h.slope_ana _) (collision_zero q w) h.reg j
      (fun _ y ↦ edge h z ref near (by omega) m k e y) (by positivity) α l)

public theorem estimate (h : Lift (param a d) g (q+1+b)) (t : FirstHit a q)
    (s : NoShort a b) (w : atStep (param a d) g b 0 = 0) (ref : a+d ∉ attracting)
    (m : d ≠ 0) (k : 1 ≤ K)
    (e : ∀ x ∈ band, comparable (param a d x) (g x) (q+1+b) K)
    (α : 0 < A) (l : ‖slope (param a d) g (q+1+b) 1‖ ≤ A) :
    ‖d‖*‖centerDerivative a q‖ ≤ cost K A := by
  exact estimate_near h t s w (by norm_num : (0:ℝ) ≤ 10) ref (fun _ ↦ param_near a d)
    m k e α l

end
end MandelbrotArea.Periods.Ramified
