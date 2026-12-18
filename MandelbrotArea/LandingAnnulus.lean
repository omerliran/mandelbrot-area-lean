module

public import MandelbrotArea.LandingDescent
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
# An unconditional alternative on each annulus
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

/-- An earlier visit in a fixed annulus with derivative smaller than
any prescribed number. -/
@[expose] public def Vanish (c : ℂ) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, r ≤ size c j ∧ size c j < 2*10^60*r ∧ ‖dyn c j‖ < ε

public lemma cut (s : InfiniteReturns c) (n : ℕ) (e : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ ε ∧ ∀ j, ‖dyn c j‖ < κ → n ≤ j := by
  obtain ⟨i,_,b⟩ := Finset.exists_min_image (Finset.range (n+1)) (fun j ↦ ‖dyn c j‖)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  refine ⟨min ε ‖dyn c i‖,lt_min e (norm_pos_iff.mpr (s.nonzero i)),min_le_left _ _,?_⟩
  intro j a
  by_contra! h
  exact (a.trans_le (min_le_right _ _)).not_ge (b _ (Finset.mem_range.mpr (by omega)))

public theorem Fast.vanish (d : Fast c r A) (s : InfiniteReturns c) (u : 0 < r)
    (a : 2*10^60 ≤ A)
    (t : ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, 0 < q ∧ size c q < δ ∧ ‖dyn c q‖ ≤ A) :
    Vanish c r := by
  intro ε e
  apply frequently_atTop.mpr
  intro n
  obtain ⟨κ,b,l,w⟩ := cut s n e
  have g : 0 < A := by linarith
  obtain ⟨q,m,h,k⟩ := t (min r (κ*r/A)) (by positivity)
  obtain ⟨v,p⟩ := lt_min_iff.mp h
  obtain ⟨j,_,_,y,z,o⟩ := d.descend (p := 1) s (by simpa using a) k m v
  rw [pow_one,pow_one] at o
  have f : ‖dyn c j‖ < κ := by
    apply lt_of_mul_lt_mul_left _ u.le
    linarith only [o,(lt_div_iff₀ g).mp p,mul_le_mul_of_nonneg_right y (norm_nonneg (dyn c j)),
      mul_le_mul_of_nonneg_left k (size_pos s m).le]
  exact ⟨j,w j f,y,z,f.trans_le l⟩

public theorem annuli : ∃ A : ℝ, 0 < A ∧ ∀ c : ℂ, InfiniteReturns c → ∀ r : ℝ, 0 < r →
    Vanish c r ∨ ∃ n : ℕ, 0 < n ∧ ∃ z, ‖z‖ < 6*10^60*r ∧ Slow c z n A 12 := by
  obtain ⟨K,_,d⟩ := Carve.uniform_return
  let L : ℝ := max K (2*10^60)
  have a : 2*10^60 ≤ L := le_max_right _ _
  refine ⟨24*10^60*L,by have : 0 < L := by linarith
                        positivity,?_⟩
  intro c s r p
  by_cases t : Fast c r L
  · left
    apply t.vanish s p a
    intro δ u
    obtain ⟨i,v,w⟩ := (d c s δ u).exists
    exact ⟨i+1,Nat.succ_pos _,by rwa [size,zero_start],w.le.trans (le_max_left _ _)⟩
  unfold Fast at t
  push Not at t
  exact Or.inr t

public theorem alternative (s : InfiniteReturns c) :
    (∃ A : ℝ, 0 < A ∧ Supply c A) ∨
      ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R ≤ r → Vanish c R := by
  obtain ⟨A,a,k⟩ := annuli
  by_cases v : Supply c A
  · exact Or.inl ⟨A,a,v⟩
  unfold Supply at v
  push Not at v
  obtain ⟨r,p,g⟩ := v
  right
  refine ⟨r/(6*10^60),by positivity,fun R b h ↦ (k c s R b).resolve_right ?_⟩
  rintro ⟨n,m,z,d,w⟩
  exact g n m z (by linarith only [d,(le_div_iff₀ (by norm_num : (0:ℝ) < 6*10^60)).mp h]) w

end Landing

end
end MandelbrotArea.Periods.Ramified
