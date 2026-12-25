module

public import MandelbrotArea.DiskIndexLift
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-!
# Nonnegative winding indices by continuous factorization
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal unitInterval

namespace MandelbrotArea.Periods.Parapuzzle.DiskIndex
noncomputable section

variable {c x y z w a b : ℂ} {r R B ε δ L K A : ℝ} {U V S T E X : Set ℂ}
  {f g h : ℂ → ℂ} {ι : Type} {n m i k : ℕ}

/-- A nonnegative local index, represented on S by an explicit
nonvanishing exponential factor after the power has been removed. -/
@[expose] public def Power (f : ℂ → ℂ) (x : ℂ) (n : ℕ) (S : Set ℂ) : Prop :=
  ∃ g : ℂ → ℂ, ContinuousOn g S ∧ ∀ z ∈ S, f z = (z-x)^n * Complex.exp (g z)

@[expose] public def Order (f : ℂ → ℂ) (x : ℂ) (n : ℕ) : Prop :=
  f x = 0 ∧ ∃ r > 0, Power f x n (closedBall x r \ {x})

public lemma Power.mono (d : Power f x n S) (t : T ⊆ S) : Power f x n T := by
  obtain ⟨g,c,e⟩ := d
  exact ⟨g,c.mono t,fun z h ↦ e z (t h)⟩

public lemma Power.congr (d : Power f x n S) (e : EqOn f g S) : Power g x n S := by
  obtain ⟨h,c,l⟩ := d
  exact ⟨h,c,fun z m ↦ (e m).symm.trans (l z m)⟩

public lemma Power.nonzero (d : Power f x n S) (h : z ∈ S) (e : z ≠ x) : f z ≠ 0 := by
  obtain ⟨g,_,l⟩ := d
  rw [l z h]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr e)) (Complex.exp_ne_zero _)

public lemma Power.continuous (d : Power f x n S) : ContinuousOn f S := by
  obtain ⟨g,c,l⟩ := d
  exact (((continuousOn_id.sub continuousOn_const).pow n).mul
    (Complex.continuous_exp.comp_continuousOn c)).congr (fun _ h ↦ l _ h)

public lemma power_zero : Power f x 0 S ↔ Logged f S := by
  unfold Power Logged
  simp only [pow_zero,one_mul,eq_comm (a:=f _)]

public lemma Power.log_quotient (d : Power f x n S) (m : ∀ z ∈ S, z ≠ x) :
    Logged (fun z ↦ f z / (z-x)^n) S := by
  obtain ⟨g,c,e⟩ := d
  refine ⟨g,c,fun z h ↦ ?_⟩
  dsimp only
  rw [e z h,mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (m z h)))]

public lemma of_log_quotient (d : Logged (fun z ↦ f z / (z-x)^n) S)
    (m : ∀ z ∈ S, z ≠ x) : Power f x n S := by
  obtain ⟨g,c,e⟩ := d
  refine ⟨g,c,fun z h ↦ ?_⟩
  rw [e z h,mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (m z h)))]

public lemma Power.mul (d : Power f x n S) (e : Power g x m S) :
    Power (fun z ↦ f z * g z) x (n+m) S := by
  obtain ⟨F,t,a⟩ := d
  obtain ⟨G,u,b⟩ := e
  refine ⟨fun z ↦ F z + G z,t.add u,fun z h ↦ ?_⟩
  dsimp only
  rw [a z h,b z h,Complex.exp_add,pow_add,mul_mul_mul_comm]

public lemma Power.mul_logged (d : Power f x n S) (l : Logged g S) :
    Power (fun z ↦ f z * g z) x n S := d.mul (power_zero.mpr l)

public lemma Power.pow (d : Power f x n S) (m : ℕ) :
    Power (fun z ↦ (f z)^m) x (n*m) S := by
  obtain ⟨g,t,e⟩ := d
  refine ⟨fun z ↦ (m:ℂ)*g z,continuousOn_const.mul t,fun z h ↦ ?_⟩
  dsimp only
  rw [e z h,Complex.exp_nat_mul,mul_pow,pow_mul]

public lemma sphere_ne (p : 0 < r) (m : z ∈ sphere x r) : z ≠ x :=
  dist_pos.mp ((mem_sphere.mp m).symm ▸ p)

public lemma Power.inward (l : Power f x n (sphere x r)) (p : 0 < r)
    (d : ContinuousOn f (closedBall x r \ {x}))
    (e : ∀ z ∈ closedBall x r \ {x}, f z ≠ 0) : Power f x n (closedBall x r \ {x}) := by
  have t (z) (h : z ∈ closedBall x r \ {x}) : (z-x)^n ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr h.2)
  exact of_log_quotient (radial_log p
    (d.div ((continuousOn_id.sub continuousOn_const).pow _) t)
    (fun z h ↦ div_ne_zero (e z h) (t z h))
    (l.log_quotient (fun _ m ↦ sphere_ne p m))) (fun _ h ↦ h.2)

public lemma Order.circle (l : Order f x n) :
    ∃ R > 0, ∀ r, 0 < r → r ≤ R → Power f x n (sphere x r) := by
  obtain ⟨_,R,p,g⟩ := l
  exact ⟨R,p,fun _ q t ↦ g.mono (fun _ h ↦ ⟨mem_closedBall.mpr
    ((mem_sphere.mp h).trans_le t),sphere_ne q h⟩)⟩

/-- The exponent in a factorization is unique, by taking the winding
number of a single circle. -/
public theorem Power.unique (d : Power f x n (sphere x r)) (e : Power f x m (sphere x r))
    (p : 0 < r) : n = m := by
  let θ := fun t : ℝ ↦ (t:ℂ) * (2*π*Complex.I)
  let L := fun t : ℝ ↦ Complex.log (r:ℂ) + θ t
  let γ := fun t : ℝ ↦ x + Complex.exp (L t)
  have H : Continuous L := by unfold L θ; fun_prop
  have g : Continuous γ := continuous_const.add (Complex.continuous_exp.comp H)
  have n₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have h (t : ℝ) : γ t ∈ sphere x r := by
    rw [mem_sphere,dist_eq_norm]
    unfold γ L θ
    rw [add_sub_cancel_left,Complex.exp_add,Complex.exp_log n₀,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg p.le,Complex.norm_exp]
    simp [Complex.mul_re]
  have b : γ 0 = γ 1 := by
    simp [γ,L,θ,Complex.exp_add,Complex.exp_two_pi_mul_I]
  have j (n) (a : Power f x n (sphere x r)) : loopWind (f ∘ γ) 0 = n := by
    have k := a.continuous.comp_continuous g h
    have v : ∀ t ∈ Icc (0:ℝ) 1, (f ∘ γ) t ≠ 0 := fun t _ ↦ a.nonzero (h t) (sphere_ne p (h t))
    obtain ⟨w,u,q⟩ := a
    have W := u.comp_continuous g h
    refine loopWind_eq_of_lift k.continuousOn (congrArg f b) v
      (L:=fun t ↦ (n:ℂ)*L t + w (γ t))
      ((continuous_const.mul H).add W).continuousOn (fun t _ ↦ ?_) ?_
    · rw [Complex.exp_add,Complex.exp_nat_mul,comp_apply,sub_zero,q _ (h t)]
      simp [γ]
    rw [b]
    simp [L,θ]
    ring
  exact_mod_cast (j _ d).symm.trans (j _ e)

public lemma Order.unique (d : Order f x n) (e : Order f x m) : n = m := by
  obtain ⟨r,p,v⟩ := d.circle
  obtain ⟨R,q,w⟩ := e.circle
  have t := lt_min p q
  exact (v _ t (min_le_left _ _)).unique (w _ t (min_le_right _ _)) t

end
end MandelbrotArea.Periods.Parapuzzle.DiskIndex
