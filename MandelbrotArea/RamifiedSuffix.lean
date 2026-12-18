module

public import MandelbrotArea.RamifiedPeers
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
# Budget for the last descent to zero near an obstruction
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

/-- Given a marked root and no shorter center, all early critical values are
large compared to the square root of its displacement. -/
public theorem earlier_size (h : Rigidity.Anchor a R q f)
    (w : NoShort a q) (high : gapCost 4096 < R*‖centerDerivative a q‖)
    (t : 0 < ε) (u : ε ≤ 1/2) (b : 1 ≤ K)
    (d : 10^98 * (10^121*K^2/ε) * dist x a < R)
    (o : Outside x q ε) (m : f x = quad x z) :
    ∀ i < q, K * ‖z‖ ≤ ‖critical i x‖ := by
  intro i j
  obtain ⟨y,l,e⟩ := Contraction.Carve.Clearance.earlier o t u j
  obtain ⟨r,k⟩ := Preimages.nearest_exists
    (Marked.first_hit h.pull (mem_ball_self h.pos) h.base) (by omega) w
  have p : 1 ≤ 10^121*K^2/ε :=
    (le_div_iff₀ t).mpr (by linarith only [u,one_le_pow₀ b (n := 2)])
  have a := k.point_drop h high p d _ l
  rw [m,dist_comm,offset_sq,div_mul_eq_mul_div,div_le_iff₀ t] at a
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  linarith only [a,e]

public lemma early_comparable (e : (quad x)^[q+1] w = 0) (h : Hole x q (‖w‖^2)) :
    comparable x w (q+1) 1 := by
  intro j l
  rw [one_mul]
  rcases j with _|j
  · exact le_rfl
  have k : Preimages.Earlier x q ((quad x)^[j+2] w) := by
    refine ⟨q+1-(j+2),by omega,?_⟩
    rwa [← iterate_add_apply,Nat.sub_add_cancel (by omega)]
  have u := h _ k
  rw [iterate_succ_apply',dist_comm,offset_sq] at u
  exact le_of_sq_le_sq u (norm_nonneg _)

public theorem last_bound (l : 0 ≤ L) (α : 0 < A) :
    ∃ W : ℝ, 0 < W ∧ ∀ {c a x w : ℂ} {q : ℕ} {R : ℝ} {f},
      c ∉ attracting → 0 < R → R ≤ 1 → Pull a R q f → f a = a →
      x ≠ a → 64*dist x a ≤ Marked.windowRadius R → dist c a ≤ L*dist x a →
      f x = quad x w → comparable x w (q+1) 1 → ‖mulAt x w (q+1)‖ ≤ A →
      dist c a * ‖centerDerivative a q‖ ≤ W := by
  obtain ⟨K,k,b⟩ := comparisons le_rfl
  refine ⟨L*cost K A (L+9)+1,by unfold cost; positivity,?_⟩
  intro c a x w q R f s p v h e d t m i u y
  let z := x-a
  have z' : z ≠ 0 := sub_ne_zero.mpr d
  have n : dist x a = ‖z‖ := dist_eq_norm _ _
  have j : a+z = x := add_sub_cancel _ _
  have q' : Marked.Based a R q f := ⟨p,v,h,e⟩
  have g : Single a (Marked.windowRadius R) q 0 f := by
    refine ⟨Route.restrict h (Marked.window_sub p),e,?_⟩
    rintro x x' (_|i) l z
    · exact ⟨rfl,q'.unique x' z⟩
    omega
  obtain ⟨Y,U,T,J⟩ := g.construct (z := w) z' (by rwa [← n]) (by rwa [j,iterate_one])
  have B := g.first (Marked.window_pos p)
  have near (u : ℂ) (a' : ‖u‖ = 3) : dist c (param a z u) ≤ (L+9)*‖z‖ := by
    refine (dist_triangle _ a _).trans ?_
    rw [dist_comm a,param_dist,a']
    rw [n] at m
    linarith only [m]
  have s' : NoShort a 0 := by
    obtain ⟨H,h₀,_⟩ := Sublevel.exact_center B
    rw [← h₀]
    exact (before H (Dirichlet.center_in H)).weaken (Nat.zero_le _)
  have l' := estimate_near U B s' J (by positivity : 0 ≤ L+9) s near z' k
    (b U (by rwa [T,param_one,j])) α (by rwa [slope,param_one,T,j])
  apply le_trans (mul_le_mul_of_nonneg_right m (norm_nonneg _))
  rw [n,mul_assoc]
  exact (mul_le_mul_of_nonneg_left l' l).trans (le_add_of_nonneg_right zero_le_one)

end
end MandelbrotArea.Periods.Ramified
