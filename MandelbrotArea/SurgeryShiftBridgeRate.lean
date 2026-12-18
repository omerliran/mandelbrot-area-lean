module

public import MandelbrotArea.SurgeryShiftBridgeData
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# Derivative lower bounds along a corridor avoiding earlier roots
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

public theorem rate (k : 1 ≤ K) (e : 0 < η) (v : η ≤ 1)
    (a : 0 < ι) (l : ι ≤ η) (q : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∀ {c x z : ℂ} {m J : ℕ} {M d : ℝ},
      c ∉ attracting → m < q*(J+1) → 0 < M → (∀ i ≤ m, M ≤ ‖dyn c i‖) →
      0 < d → (∀ y, Earlier c J y → 10^126*ι*d ≤ dist y c) →
      dist x c ≤ K*d → z ∈ Tube x (marks c m) K η d →
      β*M ≤ 8*K*‖deriv ((quad c)^[m]) z‖ := by
  obtain ⟨ε,p,u,h⟩ := Blocks.rule q
  obtain ⟨α,t,b,y⟩ := before k e v q
  let β := ε*α^2*ι/1024
  have j : 0 < β := by unfold β;positivity
  refine ⟨β,j,?_⟩
  intro c x z m J M d s H w B P U i Y
  let r := Real.sqrt (ι*d)
  have F : First c J r := first s a P U
  have E : r^2 = ι*d := Real.sq_sqrt (by positivity)
  have I : r^2 ≤ η*d := E.trans_le (mul_le_mul_of_nonneg_right l P.le)
  have Z := y F H I i Y
  obtain ⟨C,D,_⟩ := bands Y i
  have V : 0 < ε*(α*r)^2*M/1024 := by have := F.pos;positivity
  have T : ε*(α*r)^2*M/1024 ≤ ε*(α*r)^2*M := by linarith only [V]
  have d' : ε*(α*r)^2 ≤ dist z c :=
    (mul_le_of_le_one_left (sq_nonneg _) u).trans
      ((pow_le_pow_left₀ (mul_pos t F.pos).le (mul_le_of_le_one_left F.pos.le b) 2).trans
        (I.trans C))
  have g : 514*(ε*(α*r)^2*M/1024) < dist z c*M := by
    linarith only [mul_le_mul_of_nonneg_right d' w.le,V]
  have X := (h.free (F.mono (mul_pos t F.pos) (mul_le_of_le_one_left F.pos.le b)) H w B Z T g).floor V
  rw [mul_pow,E] at X
  apply le_of_mul_le_mul_left _ P
  unfold β
  linarith only [X,mul_le_mul_of_nonneg_right D (norm_nonneg (deriv ((quad c)^[m]) z))]

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
