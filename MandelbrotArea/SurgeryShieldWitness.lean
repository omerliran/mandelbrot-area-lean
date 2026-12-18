module

public import MandelbrotArea.SurgeryShieldPair
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Two marked precritical points for a segment of the critical orbit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public structure Witness (c y w : ℂ) (i m q : ℕ) (C L : ℝ) : Prop where
  left : ∃ j ≤ q, (quad c)^[j] y = 0
  right : ∃ j ≤ q, (quad c)^[j] w = 0
  distinct : w ≠ y
  source : ∀ z, ∀ j, (quad c)^[j] z = 0 →
    dist y ((quad c)^[i] 0) ≤ L * dist z ((quad c)^[i] 0)
  upper : dist ((quad c)^[i+m] 0) y ≤ C * dist w y
  lower : dist w y ≤ C * dist ((quad c)^[i+m] 0) y

public theorem witness (a : ReturnJet.Phase c p n) (h : 1/2 ≤ ‖mulAt c p (n+1)‖)
    (t : 8 ≤ k*(1-‖mulAt c p (n+1)‖)) :
    let B := factor (1-‖mulAt c p (n+1)‖)
    ∃ y w, Witness c y w ((n+1)*(4*k)) ((n+1)*k) ((n+1)+(n+1)*k) (6*B^2) (4*loss B) := by
  intro B
  obtain ⟨g,U,d⟩ := large a
  obtain ⟨y,i,l,o,j,r⟩ := clearance d h t
  obtain ⟨w,v,k₀,m,q,e⟩ := pair a h j
  have b : 1 ≤ B := factor_large (sub_pos.mpr a.multiplier_lt)
    (sub_le_self _ (norm_nonneg _))
  have p₀ : 0 < ‖p‖ := by linarith only [d.center (by linarith only [h]),d.pos]
  obtain ⟨u,s,_⟩ := Depth.range (pow_nonneg (norm_nonneg _) k) (Depth.power (norm_nonneg _) t)
  rw [← pow_mul,mul_comm k] at u s
  obtain ⟨x,z⟩ := relative d h s o
  have y₀ : ‖p‖ ≤ 2*B*dist y ((quad c)^[(n+1)*(5*k)] 0) := by
    linarith only [puncture d h o,mul_le_mul_of_nonneg_left x (zero_le_one.trans b)]
  obtain ⟨f,E,F⟩ := comparable b p₀ q e y₀ (z.trans
    (mul_le_mul_of_nonneg_left j (by norm_num)))
  have J : (n+1)*(4*k)+(n+1)*k = (n+1)*(5*k) := by ring
  refine ⟨y,w,⟨i,l,o⟩,⟨v,by omega,m⟩,dist_pos.mp f,?_,?_,?_⟩
  · intro v₀ a₀ b₀
    have g := (relative d h u o).2
    have Q := (relative d h u b₀).1
    linarith only [g,r _ _ b₀,mul_le_mul_of_nonneg_left Q (zero_le_one.trans (loss_large b))]
  · rw [J,dist_comm ((quad c)^[(n+1)*(5*k)] 0) y]
    exact E
  rw [J,dist_comm ((quad c)^[(n+1)*(5*k)] 0) y]
  exact F

end Shield

end
end MandelbrotArea.Periods.Surgery
