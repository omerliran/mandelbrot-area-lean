module

public import MandelbrotArea.DyadicUniqueness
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
# Actual nested restrictive intervals at the unique real parameter

The intervals shrink to zero. At each scale the first return maps
the interval into itself and all earlier translates are disjoint.
The statement concerns the real line inside the complex dynamical plane.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def core (t : ℝ) (j : ℕ) : Set ℂ :=
  Complex.ofReal '' Icc (-p j t) (p j t)

public theorem phase_value (j : ℕ) (t x : ℝ) :
    (quad (-(t:ℂ)))^[2^j] (x:ℂ) = ((-1:ℝ)^(j+1)*G j t (x^2):ℝ) := by
  rw [← time_succ,iterate_succ_apply,quad,← Complex.ofReal_pow,conjugate]
  push_cast
  rfl

private theorem disjoint_orbit {f : ℂ → ℂ} {S : Set ℂ} {q i k : ℕ}
    (hit : MapsTo (f^[q]) S S) (avoid : ∀ b : ℕ, 0 < b → b < q → ∀ x ∈ S, f^[b] x ∉ S)
    (l : i < k) (b : k < q) : Disjoint (f^[i] '' S) (f^[k] '' S) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  have g := congrArg (f^[q-i]) e
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ q),
    show q-i+k=k-i+q by omega,iterate_add_apply] at g
  exact avoid (k-i) (by omega) (by omega) _ (hit hy) (g.symm ▸ hit hx)

namespace Itinerary

variable {t : ℝ} (d : Itinerary t)
include d

public lemma controls (j : ℕ) : Controlled j t := (d.history j).control (d j).1

public lemma steps (j : ℕ) : Ratio j t := ⟨(d (j+1)).1.le,(d j).2⟩

public lemma decrease (j : ℕ) : p (j+1) t < p j t := by linarith [(d j).1,(d j).2]

public lemma nested (j : ℕ) : core t (j+1) ⊆ core t j :=
  image_mono (Icc_subset_Icc (neg_le_neg (d.decrease j).le) (d.decrease j).le)

public lemma real_zero (j : ℕ) : 0 ∈ core t j :=
  ⟨0,⟨neg_nonpos.mpr (d j).1.le,(d j).1.le⟩,Complex.ofReal_zero⟩

public lemma vanishes : Tendsto (fun j ↦ p j t) atTop (𝓝 0) := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 42/100) (by norm_num)).mul_const t
  rw [zero_mul] at u
  exact squeeze_zero (fun j ↦ (d j).1.le) (fun j ↦ (d.history j).height) u

public theorem maps (j : ℕ) : MapsTo ((quad (-(t:ℂ)))^[2^j]) (core t j) (core t j) := by
  rintro _ ⟨x,hx,rfl⟩
  have s := d.controls j
  have b : x^2 ∈ segment j t :=
    ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2⟩
  have u : G j t (x^2) ≤ p j t := s.G_anti start b b.1
  have l : -p (j+1) t ≤ G j t (x^2) := by
    rw [p_next,neg_neg]
    exact s.G_anti b finish b.2
  rw [phase_value]
  refine ⟨_,abs_le.mp ?_,rfl⟩
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_le.mpr ⟨by linarith [d.decrease j],u⟩

public theorem split (j : ℕ) (z : ℂ) (hz : z ∈ core t (j+1)) :
    (quad (-(t:ℂ)))^[2^j] z ∉ core t (j+1) := by
  obtain ⟨x,hx,rfl⟩ := hz
  have b : x^2 ∈ segment (j+1) t :=
    ⟨sq_nonneg _,by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2⟩
  rw [phase_value]
  rintro ⟨y,hy,e⟩
  have u := Complex.ofReal_injective e
  have k := abs_le.mpr hy
  rw [u,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at k
  have q := pow_le_pow_left₀ (abs_nonneg _) k 2
  rw [sq_abs] at q
  exact ((d.controls j).separation (d.steps j) b).not_ge q

public theorem avoid (j : ℕ) :
    ∀ b : ℕ, 0 < b → b < 2^j → ∀ x ∈ core t j, (quad (-(t:ℂ)))^[b] x ∉ core t j := by
  induction j with
  | zero => intro b p q; simp at q; omega
  | succ j ih =>
    intro b p q x hx y
    rw [pow_succ] at q
    rcases lt_trichotomy b (2^j) with a|rfl|a
    · exact ih b p a x (d.nested j hx) (d.nested j y)
    · exact d.split j x hx y
    · rw [← Nat.sub_add_cancel a.le,iterate_add_apply] at y
      exact ih (b-2^j) (by omega) (by omega) _ (d.maps j (d.nested j hx)) (d.nested j y)

public theorem restrictive (j : ℕ) {i k : ℕ} (l : i < k) (b : k < 2^j) :
    Disjoint ((quad (-(t:ℂ)))^[i] '' core t j) ((quad (-(t:ℂ)))^[k] '' core t j) :=
  disjoint_orbit (d.maps j) (d.avoid j) l b

end Itinerary

end
end MandelbrotArea.Periods.Doubling
