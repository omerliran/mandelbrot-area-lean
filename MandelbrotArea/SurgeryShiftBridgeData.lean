module

public import MandelbrotArea.SurgeryTwiceCoverage
public import MandelbrotArea.RescaleCrowdWindow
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
# Precritical clearance around a moving return value
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ShiftBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

@[expose] public def marks (c : ℂ) (m : ℕ) := insert c {z | Earlier c m z}

public lemma first (s : c ∉ attracting) (a : 0 < ι) (p : 0 < d)
    (u : ∀ y, Earlier c J y → 10^126*ι*d ≤ dist y c) :
    First c J (Real.sqrt (ι*d)) := by
  refine ⟨s,by positivity,fun y h ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity),← mul_assoc]
  exact u y h

public lemma bands (h : z ∈ Tube x (marks c m) K η d) (v : dist x c ≤ K*d) :
    η*d ≤ dist z c ∧ dist z c ≤ 2*K*d ∧ ∀ y, Earlier c m y → η*d ≤ dist z y := by
  refine ⟨h.2 c (mem_insert _ _),?_,fun y f ↦ h.2 y (mem_insert_of_mem _ f)⟩
  linarith only [dist_triangle z x c,h.1,v]

public theorem before (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1) (q : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c x z : ℂ} {m J : ℕ} {r d : ℝ},
      First c J r → m < q*(J+1) → r^2 ≤ η*d → dist x c ≤ K*d →
      z ∈ Tube x (marks c m) K η d → ∀ i < m, α*r ≤ ‖(quad c)^[i] z‖ := by
  have o := one_pos.trans_le k
  obtain ⟨α,a,b,g⟩ := Blocks.terminal (by positivity : 0 < η/(2*K))
    ((div_le_one (by positivity)).mpr (by linarith only [v,k])) q
  refine ⟨_,a,b,?_⟩
  intro c x z m J r d f l u w h i y
  obtain ⟨t,b',n⟩ := bands h w
  refine g f (fence (u.trans t)) y (y.trans l) ((sq_pos_of_pos f.pos).trans_le (u.trans t))
    (fun j z ↦ le_trans ?_ (n j z))
  exact (mul_le_mul_of_nonneg_left b' (by positivity : 0 ≤ η/(2*K))).trans_eq
    (by field_simp)

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
