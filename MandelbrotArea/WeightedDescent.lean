module

public import MandelbrotArea.WeightedBalance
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
# Encounter with a joint bound on a branch and its inverse
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity


public lemma Balance.rim_next (b : Balance R C B f) (d : Saving α C)
    (h : Visit c R τ i f g v) (p : 0 < R) (u : Trim v φ)
    (w : limit C * (1-‖v‖)^2 ≤ massUnit g v R τ σ ^ α) :
    Balance R C (B + massUnit g v R τ σ ^ α) (f ∘ φ) := by
  have f₀ := d.pos
  have y := mul_le_mul_of_nonneg_left (u.area_loss h.chart.target h.rim p h.chart.bound) p.le
  have z := mul_le_mul_of_nonneg_left (u.deriv_loss h.chart.target h.chart.bound h.chart.base)
    (by positivity : 0 ≤ C+1048576)
  rw [limit] at w
  unfold Balance at b ⊢
  linarith only [b,y,z,mul_le_mul_of_nonneg_left w p.le,
    mul_nonneg p.le (sq_nonneg (Univalent.Cut.radius f v / R)),
    mul_nonneg p.le (mul_nonneg (by positivity : 0 ≤ C+1048576) (sq_nonneg (1-‖v‖)))]

/-- Follow any connected set through the charts. The hypothesis on encounters
can use the orbit points retained in the source chart. -/
public theorem follow_rim (d : Saving α C) (h : InfiniteReturns c)
    (p₀ : 0 < R) (q₀ : 0 < τ) (u : Short σ τ)
    (o : IsPreconnected S) (b₀ : c ∈ S) (m₀ : MapsTo ((quad c)^[n]) S (ball 0 R))
    (mark : ∀ i ≤ n, ∀ f g v, Chart c R i f g → 256*R ≤ ‖deriv f 0‖ →
      trace c S n i ⊆ g '' disk → v ∈ disk → g v = c → Visit c R τ i f g v) :
    ∃ i ≤ n, ∃ f g v, trace c S n i ⊆ g '' disk ∧ Visit c R τ i f g v ∧
      (‖v‖ < 1/2 ∨ ¬Costly c g v i R τ σ α C ∧
        massUnit g v R τ σ ^ α < limit C * (1-‖v‖)^2) := by
  have land {i : ℕ} (l : i ≤ n) : MapsTo ((quad c)^[i]) (trace c S n i) (ball 0 R) := by
    rintro _ ⟨x,m,rfl⟩
    rw [← iterate_add_apply,Nat.add_sub_of_le l]
    exact m₀ m
  by_contra! t
  have advance (i) (l : i ≤ n)
      (r : ∃ B f g, Bill c R τ α i B ∧ Balance R C B f ∧ Chart c R i f g ∧
        trace c S n i ⊆ g '' disk) :
      ∃ B f g, Bill c R τ α (i+1) B ∧ Balance R C B f ∧ Chart c R i f g ∧
        trace c S n i ⊆ g '' disk ∧ c ∉ g '' disk := by
    obtain ⟨B,f,g,b,w,j,m⟩ := r
    by_cases y : c ∈ g '' disk
    · obtain ⟨v,k,e⟩ := y
      have a := w.reserve d p₀ b
      have z := mark _ l _ _ _ j a m k e
      obtain ⟨p,o⟩ := t _ l _ _ _ m z
      have v₀ := z.entry h p₀ q₀ p u
      obtain ⟨φ,F⟩ := trim p z.rim
      have next : Balance R C (B + massUnit g v R τ σ ^ α) (f ∘ φ) := by
        by_cases cost : Costly c g v i R τ σ α C
        · exact w.power_next d z p₀ q₀ u F cost
        exact w.rim_next d z p₀ F (o cost)
      refine ⟨_,_,_,b.add v₀,next,j.carve F,?_,j.avoids F k e⟩
      rw [image_comp]
      exact (j.inner a m (land l)).trans (image_mono F.central)
    exact ⟨_,_,_,b.skip,w,j,m,y⟩
  have atStep (i) (l : i ≤ n) :
      ∃ B f g, Bill c R τ α i B ∧ Balance R C B f ∧ Chart c R i f g ∧
        trace c S n i ⊆ g '' disk := by
    induction i with
    | zero =>
      have y : trace c S n 0 ⊆ ball 0 R := by
        rw [trace,Nat.sub_zero]
        exact m₀.image_subset
      obtain ⟨f,r,b,e⟩ := start c p₀ y
      exact ⟨0,f,f,Bill.zero _ _ _ _,Balance.initial r p₀ e,r,b⟩
    | succ i ih =>
      have k : i ≤ n := by omega
      obtain ⟨B,f,g,b,r,j,m,e⟩ := advance _ k (ih k)
      obtain ⟨φ,w,o⟩ := j.lift e (o.image _ (entire c _).continuous.continuousOn) ((steps l).mono_right m)
      exact ⟨_,_,_,b,r,w,o⟩
  obtain ⟨_,_,_,_,_,_,m,e⟩ := advance n le_rfl (atStep n le_rfl)
  exact e (m ⟨c,b₀,by simp⟩)

/-- Follow any connected set through the charts. The hypothesis on encounters
can use the orbit points retained in the source chart. -/
public theorem follow_marked (d : Saving α C) (h : InfiniteReturns c)
    (p₀ : 0 < R) (q₀ : 0 < τ) (u : Short σ τ)
    (o : IsPreconnected S) (b₀ : c ∈ S) (m₀ : MapsTo ((quad c)^[n]) S (ball 0 R))
    (mark : ∀ i ≤ n, ∀ f g v, Chart c R i f g → 256*R ≤ ‖deriv f 0‖ →
      trace c S n i ⊆ g '' disk → v ∈ disk → g v = c → Visit c R τ i f g v) :
    ∃ i ≤ n, ∃ f g v, trace c S n i ⊆ g '' disk ∧ Visit c R τ i f g v ∧
      (‖v‖ < 1/2 ∨ ¬Costly c g v i R τ σ α C) := by
  obtain ⟨i,l,f,g,v,q,r,e⟩ := follow_rim d h p₀ q₀ u o b₀ m₀ mark
  exact ⟨i,l,f,g,v,q,r,e.imp_right And.left⟩

public theorem encounter (d : Saving α C) (h : InfiniteReturns c)
    (s : First c R τ n S) (q : τ ≤ 1/8) (u : Short σ τ) :
    ∃ i ≤ n, ∃ f g v, Visit c R τ i f g v ∧
      (‖v‖ < 1/2 ∨ ¬Costly c g v i R τ σ α C) := by
  obtain ⟨i,l,f,g,v,_,a⟩ := follow_marked d h s.pos s.rate u s.wide.1 s.wide.2.1
    s.wide.2.2.1 (fun _ l _ _ _ ↦ visit s q l)
  exact ⟨i,l,f,g,v,a⟩

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
