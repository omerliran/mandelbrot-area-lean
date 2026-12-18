module

public import MandelbrotArea.ShortestMarked
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Comparing square roots at the ends of a continuum

The moving point x lies off the continuum A joining p to b. Normalize
the linear function z ↦ x-z by its value at b. Along a transfer, the
ratio has a square root fixed at b and its value at p records a sign.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


@[expose] public def factor (b x z : ℂ) := (x-z)/(x-b)

public lemma nonzero (u : x ∉ A) (m : b ∈ A) (v : z ∈ A) : factor b x z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr fun e ↦ u (e.symm ▸ v)) (sub_ne_zero.mpr fun e ↦ u (e.symm ▸ m))

public structure Transfer (A : Set ℂ) (b x y : ℂ) (f : ℂ → ℂ) : Prop where
  cont : ContinuousOn f A
  base : f b = 1
  eqn : ∀ z ∈ A, f z ^ 2 * factor b x z = factor b y z

namespace Transfer

public lemma refl (A : Set ℂ) (b x : ℂ) : Transfer A b x x (fun _ ↦ 1) :=
  ⟨continuousOn_const,rfl,by simp⟩

public lemma trans (h : Transfer A b x y f) (k : Transfer A b y z g) :
    Transfer A b x z (fun t ↦ g t * f t) :=
  ⟨k.cont.mul h.cont,by simp [k.base,h.base],fun t u ↦ by
    rw [mul_pow,mul_assoc,h.eqn _ u,k.eqn _ u]⟩

public lemma ne (h : Transfer A b x y f) (m : b ∈ A) (l : y ∉ A) (a : z ∈ A) :
    f z ≠ 0 := by
  intro e
  have v := h.eqn _ a
  rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at v
  exact nonzero l m a v.symm

public lemma symm (h : Transfer A b x y f) (m : b ∈ A) (l : y ∉ A) :
    Transfer A b y x (fun t ↦ (f t)⁻¹) := by
  refine ⟨h.cont.inv₀ (fun _ a ↦ h.ne m l a),by simp [h.base],fun z v ↦ ?_⟩
  rw [inv_pow,← h.eqn _ v,inv_mul_cancel_left₀ (pow_ne_zero _ (h.ne m l v))]

public lemma restrict (h : Transfer A b x y f) (s : B ⊆ A) : Transfer B b x y f :=
  ⟨h.cont.mono s,h.base,fun _ j ↦ h.eqn _ (s j)⟩

public lemma same (h : Transfer A b x x f) (m : b ∈ A) (l : x ∉ A)
    (v : p ∈ A) (d : IsPreconnected A) : f p = 1 := by
  have u (z) (s : z ∈ A) : f z = 1 ∨ f z = -1 :=
    eq_or_eq_neg_of_sq_eq_sq (f z) 1 (mul_right_cancel₀ (nonzero l m s)
      (by rw [h.eqn z s,one_pow,one_mul]))
  have r := Julia.sign d (Complex.continuous_re.comp_continuousOn h.cont)
    (fun z s ↦ by rcases u _ s with j|j <;> simp [j]) v m
  apply (u _ v).resolve_right
  intro e
  norm_num [h.base,e] at r

end Transfer

@[expose] public def Signed (A : Set ℂ) (p b : ℂ) (a d : ℂ × ℂ) :=
  ∃ f, Transfer A b a.1 d.1 f ∧ f p * a.2 = d.2

@[expose] public def change (a : ℂ × ℂ) := (a.1,-a.2)

public lemma Signed.refl (A : Set ℂ) (p b : ℂ) (a : ℂ × ℂ) : Signed A p b a a :=
  ⟨_,Transfer.refl _ _ _,one_mul _⟩

public lemma Signed.trans (h : Signed A p b a d) (l : Signed A p b d e) :
    Signed A p b a e := by
  obtain ⟨_,f,i⟩ := h
  obtain ⟨_,g,j⟩ := l
  exact ⟨_,f.trans g,by rw [mul_assoc,i,j]⟩

public lemma Signed.symm (h : Signed A p b a d) (m : b ∈ A) (u : p ∈ A) (l : d.1 ∉ A) :
    Signed A p b d a := by
  obtain ⟨f,t,j⟩ := h
  exact ⟨_,t.symm m l,by rw [← j,inv_mul_cancel_left₀ (t.ne m l u)]⟩

public lemma Signed.turn (h : Signed A p b a d) : Signed A p b (change a) (change d) := by
  obtain ⟨f,t,j⟩ := h
  exact ⟨_,t,by simp [Separation.change,j]⟩

public lemma Signed.distinct (m : b ∈ A) (u : p ∈ A) (l : a.1 ∉ A)
    (d : IsPreconnected A) (v : a.2 ≠ 0) : ¬ Signed A p b a (change a) := by
  rintro ⟨f,t,j⟩
  change f p * a.2 = -a.2 at j
  rw [(show Transfer A b a.1 a.1 f from t).same m l u d,one_mul] at j
  exact v (neg_eq_self.mp j.symm)

end
end MandelbrotArea.Periods.Renorm.Separation
