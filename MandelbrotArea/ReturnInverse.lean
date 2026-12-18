module

public import MandelbrotArea.RealDiameters
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Holomorphic inverse branch over a round target

Every real monotone interval in a route yields the same explicit
inverse. The inverse is analytic throughout the disk with diameter
equal to the image interval. All identities are for actual iterates.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def poly (t : ℝ) : ℕ → ℂ → ℂ
  | 0, z => (t:ℂ)-z
  | j+1, z => -poly t j (poly t j z ^ 2)

@[expose] public def back (t : ℝ) : ℕ → ℂ → ℂ
  | 0, z => (t:ℂ)-z
  | j+1, z => back t j (rightRoot (back t j (-z)))

@[expose] public def rev (t : ℝ) (j : ℕ) (z : ℂ) := back t j ((-1:ℂ)^(j+1)*z)

public lemma pow_sign (j : ℕ) : ((-1:ℂ)^(j+1))^2 = 1 := by
  rw [← pow_mul,mul_comm,pow_mul]
  norm_num

public theorem poly_value (j : ℕ) (t : ℝ) (z : ℂ) :
    (quad (-(t:ℂ)))^[2^j] z = (-1:ℂ)^(j+1) * poly t j (z^2) := by
  induction j generalizing z with
  | zero => simp [poly,quad]; ring
  | succ j ih =>
    rw [pow_succ 2 j,mul_two,iterate_add_apply,ih,ih,mul_pow,pow_sign,one_mul,
      poly,pow_succ (-1:ℂ) (j+1)]
    ring

variable {t L T a b : ℝ} {j : ℕ}

namespace Route
variable (d : Route t j L T)
include d

public lemma back_real (l : a ∈ Icc L T) : back t j (G j t a) = (a:ℂ) := by
  induction d generalizing a with
  | base => simp [back,G]
  | next prior sub pos outer ih =>
    rw [G,Complex.ofReal_neg,back,neg_neg,ih (outer a l),Complex.ofReal_pow]
    rw [right_square (by simpa using pos a l),ih (sub l)]

public theorem inverse (l : a ∈ Icc L T) (r : b ∈ Icc L T) (s : a < b) :
    ∀ z ∈ round (G j t b) (G j t a), back t j z ∈ round a b ∧
      poly t j (back t j z) = z ∧ AnalyticAt ℂ (back t j) z := by
  induction d generalizing a b with
  | base =>
    intro z hz
    refine ⟨round_reflect hz,by simp [poly,back],?_⟩
    exact analyticAt_const.sub analyticAt_id
  | @next i A B L T prior sub pos outer ih =>
    intro z hz
    have u := prior.anti (sub l) (sub r) s
    have m := pow_lt_pow_left₀ u (pos b r).le (by decide : 2 ≠ 0)
    rw [G,G] at hz
    obtain ⟨x,hx,dx⟩ := ih (outer b r) (outer a l) m (-z) (round_neg hz)
    obtain ⟨y,hy,dy⟩ := root_map (pos b r) u x
    obtain ⟨w,hw,dw⟩ := ih (sub l) (sub r) s _ y
    refine ⟨w,?_,?_⟩
    · rw [poly,back,hw,hy,hx,neg_neg]
    · have m : AnalyticAt ℂ (back t i ∘ (rightRoot ∘ back t i)) (-z) :=
        dw.comp_of_eq (dy.comp dx) rfl
      exact m.comp_of_eq (by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ -z) z) rfl

end Route

namespace Extension
variable (d : Extension t j L T a)
include d

public lemma solve {z : ℂ} (h : z ∈ ball (0:ℂ) a) :
    rev t j z ∈ round L T ∧
      (-1:ℂ)^(j+1)*poly t j (rev t j z) = z ∧ AnalyticAt ℂ (rev t j) z := by
  have e : (-1:ℂ)^(j+1)*z ∈ round (G j t T) (G j t L) := by
    rw [d.at_left,d.at_right,round_center]
    simpa using h
  obtain ⟨m,k,w⟩ := d.route.inverse (left_mem_Icc.mpr d.total.le) (right_mem_Icc.mpr d.total.le)
    d.total _ e
  refine ⟨m,?_,w.comp (analyticAt_const.mul analyticAt_id)⟩
  rw [rev,k,← mul_assoc,← sq,pow_sign,one_mul]

public lemma rev_inj : InjOn (rev t j) (ball 0 a) := by
  intro x hx y hy e
  exact (d.solve hx).2.1.symm.trans (by rw [e,(d.solve hy).2.1])

public lemma rev_on_real {u : ℝ} (l : u ∈ Icc L T) :
    rev t j ((-1:ℂ)^(j+1) * (G j t u:ℂ)) = (u:ℂ) := by
  rw [rev,← mul_assoc,← sq,pow_sign,one_mul,d.route.back_real l]

end Extension

end
end MandelbrotArea.Periods.Doubling
