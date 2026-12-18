module

public import MandelbrotArea.CuspHistory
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
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A uniform lower bound on the target radius throughout the pullback
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

@[expose] public def Through (c : ℂ) (R : ℝ) (i : ℕ) (S : Set ℂ) :=
  ∃ B f g, Record c R i B ∧ 1024*R ≤ ‖deriv f 0‖ + 2048*R*B ∧
    Chart c R i f g ∧ S ⊆ g '' disk

@[expose] public def CanCut (c : ℂ) (R : ℝ) (i : ℕ) (S : Set ℂ) :=
  ∀ f g v, Chart c R i f g → 256*R ≤ ‖deriv f 0‖ → S ⊆ g '' disk → v ∈ disk → g v = c →
    Away c R i (g 0) ∧ 1-‖v‖ ≤ (1/10^25)^2

@[expose] public def Along (c : ℂ) (R : ℝ) (i : ℕ) (S : Set ℂ) :=
  ∀ j < i, CanCut c R j ((quad c)^[i-j] '' S)

public lemma along_all (s : Spacing c R n) (u : Shallow c R n) (l : i < n) :
    CanCut c R i S := by
  intro f g v h _ _ m e
  exact ⟨s.away l.le ((h.solves _ Charts.center_mem).trans h.base),u _ l _ _ _ h m e⟩

variable (p : 0 < R)
include p

public lemma lower (h : Record c R i B)
    (d : 1024*R ≤ ‖deriv f 0‖ + 2048*R*B) : 512*R ≤ ‖deriv f 0‖ := by
  linarith only [p,d,mul_le_mul_of_nonneg_left h.bound p.le]

public lemma Through.clear (t : Through c R i S) (u : CanCut c R i S)
    (y : MapsTo ((quad c)^[i]) S (ball 0 R)) :
    ∃ B f g, Record c R (i+1) B ∧ 1024*R ≤ ‖deriv f 0‖ + 2048*R*B ∧
      Chart c R i f g ∧ S ⊆ g '' disk ∧ c ∉ g '' disk := by
  obtain ⟨B,f,g,a,d,h,m⟩ := t
  by_cases z : c ∈ g '' disk
  · obtain ⟨v,w,e⟩ := z
    have o := lower p a d
    obtain ⟨q,b⟩ := u _ _ _ h (by linarith only [o,p]) m w e
    obtain ⟨φ,F⟩ := trim (by linarith only [b] : 1/2 ≤ ‖v‖) (mem_ball_zero_iff.mp w)
    refine ⟨_,_,_,a.add (g:=g) (v:=v) ⟨⟨f,h⟩,w,e,q,b⟩,?_,h.carve F,?_,h.avoids F w e⟩
    · unfold Univalent.Punctured.loss
      linarith only [d,F.deriv_loss h.target h.bound h.base]
    rw [image_comp]
    exact (h.inner (by linarith only [o,p]) m y).trans (image_mono F.central)
  exact ⟨_,_,_,a.skip,d,h,m,z⟩

public theorem pull_along (l : Along c R i S) (k : IsPreconnected S)
    (y : MapsTo ((quad c)^[i]) S (ball 0 R)) : Through c R i S := by
  induction i generalizing S with
  | zero =>
    obtain ⟨f,h,b,e⟩ := start c p (show S ⊆ ball 0 R from y)
    exact ⟨_,_,_,Record.zero _ _,by rw [e,mul_zero,add_zero],h,b⟩
  | succ i ih =>
    have t : MapsTo ((quad c)^[i]) (quad c '' S) (ball 0 R) := by
      rintro _ ⟨x,m,rfl⟩
      rw [← iterate_succ_apply]
      exact y m
    have b := k.image _ (entire c 1).continuous.continuousOn
    have z : Along c R i (quad c '' S) := by
      intro j a
      have v := l j (by omega)
      rw [show i+1-j=i-j+1 by omega,iterate_succ,image_comp] at v
      exact v
    have q := l i (by omega)
    rw [Nat.add_sub_cancel_left,iterate_one] at q
    obtain ⟨B,f,g,a,d,h,m,e⟩ := (ih z b t).clear p q t
    obtain ⟨φ,w,o⟩ := h.lift e k (mapsTo_image _ _ |>.mono_right m)
    exact ⟨_,_,_,a,d,w,o⟩

public theorem full_along (l : Along c R i S) (k : IsPreconnected S)
    (y : MapsTo ((quad c)^[i]) S (ball 0 R)) :
    ∃ f g, Chart c R i f g ∧ S ⊆ g '' disk ∧ 512*R ≤ ‖deriv f 0‖ := by
  obtain ⟨_,_,_,a,d,h,m⟩ := pull_along p l k y
  exact ⟨_,_,h,m,lower p a d⟩

variable (s : Spacing c R n) (u : Shallow c R n)
include s u

public theorem pull (l : i ≤ n) (k : IsPreconnected S)
    (y : MapsTo ((quad c)^[i]) S (ball 0 R)) : Through c R i S :=
  pull_along p (fun _ j ↦ along_all s u (j.trans_le l)) k y

public theorem avoids_zero (l : i < n) : R ≤ ‖critical i c‖ := by
  by_contra! d
  have y : MapsTo ((quad c)^[i]) {c} (ball 0 R) := by
    rintro x rfl
    rwa [mem_ball_zero_iff,← critical_eq]
  obtain ⟨_,_,_,_,_,_,m,e⟩ := (pull p s u l.le isPreconnected_singleton y).clear p (along_all s u l) y
  exact e (m rfl)

public theorem full (l : i ≤ n) (k : IsPreconnected S)
    (y : MapsTo ((quad c)^[i]) S (ball 0 R)) :
    ∃ f g, Chart c R i f g ∧ S ⊆ g '' disk ∧ 512*R ≤ ‖deriv f 0‖ := by
  obtain ⟨_,_,_,a,d,h,m⟩ := pull p s u l k y
  exact ⟨_,_,h,m,lower p a d⟩

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
