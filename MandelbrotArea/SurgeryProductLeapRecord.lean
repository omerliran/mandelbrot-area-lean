module

public import MandelbrotArea.SurgeryProductLeapScan
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A late isolated record supplies a large branch
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ProductCopy

public structure Burst (c : ℂ) (n j q : ℕ) (B : ℝ) : Prop where
  late : n+1 < q*(j+1)
  least : ∀ k ≤ j, ‖critical j c‖ ≤ ‖critical k c‖
  absent : ∀ k, 2*q*(k+1)+(n+1) ≤ 2*q*(j+1) →
    B*‖critical j c‖ < ‖critical k c‖
  expands : ∀ k ≤ n, q*(k+1)+(n+1) ≤ 2*(q*(j+1)) →
    ‖critical k c‖ ≤ B*‖critical j c‖ → B < ‖dyn c (k+1)‖
  inverse : Backward.Inverse c (critical j c) c j (16*B^2*‖critical j c‖)
  root : ∃ d, Rescaling.Branch c n j B d ∧ d*‖dyn c j‖ = 4*B*‖critical j c‖

public lemma Burst.large (h : Burst c n j q B) : B < ‖dyn c (j+1)‖ := by
  obtain ⟨_,r,_⟩ := h.root
  exact h.expands _ r.short.le (by have := h.late; omega)
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith only [r.large]))

public theorem burst (s : c ∉ attracting) (b : 32 ≤ B) (l : j < n)
    (v : 2*(n+1) < 2*q*(j+1))
    (h : Sharp c n j (2*q) (3*(16*B^2)) (120000*(16*B^2)^2)) :
    Burst c n j q B := by
  have f : B ≤ 16*B^2 := by nlinarith only [b]
  have p : 1 ≤ 16*B^2 := by linarith only [b,f]
  have t : B ≤ 3*(16*B^2) := by linarith only [p,f]
  have w : B ≤ 120000*(16*B^2)^2 := by
    linarith only [f,p,le_self_pow₀ p (by decide : (2:ℕ) ≠ 0)]
  have e : Backward.Inverse c (critical j c) c j (16*B^2*‖critical j c‖) := by
    apply inverse s p h.least
    intro k u r
    have y : 2*q*(k+1) ≤ 2*q*(j+1) := Nat.mul_le_mul_left (2*q) (Nat.succ_le_succ u.le)
    exact (h.expands k (by omega) (by omega) r).le
  rw [Nat.mul_assoc] at v
  refine ⟨by omega,h.least,?_,?_,e,branch s b l e⟩
  · intro k u
    exact (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans_lt (h.absent _ u)
  intro k a y r
  apply w.trans_lt
  apply h.expands _ a _ (r.trans (mul_le_mul_of_nonneg_right t (norm_nonneg _)))
  rw [Nat.mul_assoc,Nat.mul_assoc 2 q]
  omega

public lemma Burst.rate (h : Burst c n j q B) :
    ∃ y ∈ zeros c n, dist y c*‖dyn c (j+1)‖ ≤ 8*‖critical j c‖^2 := by
  obtain ⟨d,r,w⟩ := h.root
  have p : 0 < B := by linarith only [r.large]
  obtain ⟨y,e,t⟩ := r.zero
  refine ⟨y,⟨_,r.short.le,e⟩,?_⟩
  rw [critical_step]
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right t.le
    (show 0 ≤ ‖critical j c‖*‖dyn c j‖ by positivity),congrArg (· * ‖critical j c‖) w]

public theorem record (p : 0 < δ) (b : 32 ≤ B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j < n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C*‖critical j c‖ ∧
          (q*(r+1) ≤ n+1 ∨ Burst c n r q B) := by
  have f : 1 ≤ 16*B^2 := by nlinarith only [b]
  obtain ⟨C,v,g⟩ := ProductLeap.scan p (by linarith only [f] : 1 ≤ 3*(16*B^2))
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 120000)
      (one_le_pow₀ (n:=2) f)) q u
  refine ⟨C,v,?_⟩
  intro c s z
  filter_upwards [g s z] with n Y
  intro h j l
  obtain ⟨r,e,a,d⟩ := Y h j l.le
  refine ⟨_,e,a,?_⟩
  rcases d with y|⟨y,w⟩
  · rw [Nat.mul_assoc] at y
    exact Or.inl (by omega)
  exact Or.inr (burst s b (by omega) y w)

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
