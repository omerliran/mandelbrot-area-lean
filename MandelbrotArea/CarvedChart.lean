module

public import MandelbrotArea.CutArea
public import MandelbrotArea.PackedLoss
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
# Pullbacks over a variable univalent target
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

public structure Chart (c : ℂ) (R : ℝ) (i : ℕ) (f g : ℂ → ℂ) : Prop where
  target : Univalent.Sheet f
  base : f 0 = 0
  bound : MapsTo f disk (ball 0 (1024*R))
  source : Univalent.Sheet g
  solves : ∀ z ∈ disk, (quad c)^[i] (g z) = f z

namespace Chart

variable (h : Chart c R i f g)
include h

public lemma slope (m : z ∈ disk) :
    ‖mulAt c (g z) i‖ * ‖deriv g z‖ = ‖deriv f z‖ := by
  have d := (state c (g z) i).2.comp z (h.source.ana _ m).differentiableAt.hasDerivAt
  have t := (h.target.ana _ m).differentiableAt.hasDerivAt
  have v := congrArg norm (d.unique (t.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds m] with w hw using h.solves _ hw)))
  rwa [norm_mul] at v

public lemma earlier (h' : Chart c R j φ ψ) (l : j < i) : ψ 0 ∉ g '' disk := by
  have x : point c (ψ 0) j = 0 := (h'.solves _ Charts.center_mem).trans h'.base
  have b : mulAt c (ψ 0) i = 0 := by
    clear h
    induction i,l using Nat.le_induction with
    | base => rw [mulAt_step,x,mul_zero,zero_mul]
    | succ j _ ih => rw [mulAt_step,ih,mul_zero]
  rintro ⟨w,t,d⟩
  have a := h.slope t
  rw [d,b,norm_zero,zero_mul] at a
  exact (norm_pos_iff.mpr (h.target.inj.deriv_ne_zero isOpen_ball t
    (h.target.ana _ t))).ne a

public lemma critical_value (d : v ∈ disk) (e : g v = c) : critical i c = f v := by
  rw [critical_eq,← h.solves _ d,e]

public lemma critical_slope (d : v ∈ disk) (e : g v = c) :
    ‖dyn c i‖ * ‖deriv g v‖ = ‖deriv f v‖ := by
  have b := h.slope d
  rw [e] at b
  exact b

public lemma carve (a : Trim v φ) : Chart c R i (f ∘ φ) (g ∘ φ) :=
  ⟨a.remaining h.target,by rw [comp_apply,a.zero,h.base],
    h.bound.comp a.into,a.remaining h.source,fun _ b ↦ h.solves _ (a.into b)⟩

public lemma avoids (a : Trim v φ) (d : v ∈ disk) (e : g v = c) :
    c ∉ (g ∘ φ) '' disk := by
  rintro ⟨z,m,t⟩
  have b := h.source.inj (a.into m) d (t.trans e.symm)
  have u := a.avoids _ m
  rw [b,dist_self] at u
  linarith [mem_ball_zero_iff.mp d]

public lemma inner (m : 256*R ≤ ‖deriv f 0‖) (s : S ⊆ g '' disk)
    (t : MapsTo ((quad c)^[i]) S (ball 0 R)) : S ⊆ g '' ball 0 (1/64) := by
  intro x d
  obtain ⟨w,b,rfl⟩ := s d
  have u := t d
  rw [h.solves _ b] at u
  obtain ⟨y,l,z⟩ := on_inner h.target h.base m u
  have e := h.target.inj (ball_subset_ball (by norm_num : (1:ℝ)/64 ≤ 1) l) b z
  exact ⟨y,l,congrArg g e⟩

end Chart

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
