module

public import MandelbrotArea.SurgeryProductFlatScaled
public import MandelbrotArea.RimReturnGapSweepHole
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
# Uniform inverse windows at comparable derivative scales
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace WideFlat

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
open ShortLift MassLift LocalCubic.Target
open ProductFlat
open Gap.RigidReturn
variable {I : Finset ℕ} {N : ℕ}

@[expose] public def DiskAt (c y : ℂ) (k : ℕ) (R ε : ℝ) : Prop :=
  ∀ w ∈ closedBall y (R/100000000), dist ((quad c)^[k] w) w ≤ ε*R

@[expose] public def Return (c y : ℂ) (m : ℕ) (R ε : ℝ) : Prop :=
  ∃ k, 0 < k ∧ k < m ∧ DiskAt c y k R ε

public structure Window (c x y : ℂ) (k : ℕ) (R : ℝ) : Prop where
  pos : 0 < R
  close : dist ((quad c)^[k] x) y ≤ R/1000000000
  inv : Backward.Inverse c ((quad c)^[k] x) x k (R/2)
  lower : 1/16 ≤ ‖deriv ((quad c)^[k]) x‖
  upper : ‖deriv ((quad c)^[k]) x‖ ≤ 16

public lemma window (p : 0 < R) (a : 0 < D) (w : Start c y m R)
    (u : D ≤ ‖dyn c i‖ ∧ ‖dyn c i‖ ≤ 16*D)
    (v : D ≤ ‖dyn c j‖ ∧ ‖dyn c j‖ ≤ 16*D)
    (e : dist (critical j c) y ≤ R/1000000000) (l : i ≤ j) (s : j-i < m) :
    Window c (critical i c) y (j-i) R := by
  have f : (quad c)^[j-i] (critical i c) = critical j c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l,← critical_eq]
  have d := congrArg norm (dyn_add c i (j-i))
  rw [Nat.sub_add_cancel l,norm_mul] at d
  have r := a.trans_le u.1
  refine ⟨p,f.symm ▸ e,?_,?_,?_⟩
  · refine land (by positivity) rfl ?_
    intro k h
    rw [f]
    linarith only [w k (by omega),dist_triangle (critical k c) (critical j c) y,e,p]
  · apply le_of_mul_le_mul_right _ r
    linarith only [d,v.1,u.2]
  apply le_of_mul_le_mul_right _ r
  linarith only [d,u.1,v.2]

public lemma Window.bounded (h : Window c x y k R)
    (e : z ∈ closedBall x (64*(R/1000000))) :
    dist ((quad c)^[k] z) y ≤ 2*R := by
  have a := mul_le_mul_of_nonneg_left h.upper (dist_nonneg (x:=z) (y:=x))
  have b := mem_closedBall.mp e
  have d := (InnerBridge.move h.inv (x:=z) (by linarith only [a,b,h.pos])).1
  linarith only [a,b,d,h.pos,h.close,dist_triangle ((quad c)^[k] z) ((quad c)^[k] x) y]

public lemma Window.covers (h : Window c x y k R) :
    closedBall y (R/100000000) ⊆ (quad c)^[k] '' closedBall x (2*(R/1000000)) := by
  have p := h.pos
  have d := mul_le_mul_of_nonneg_left h.upper p.le
  have g := Cascade.image_disk (r:=2*(R/1000000)) (by linarith only [p,d]) h.inv
  apply Subset.trans _ (image_mono ball_subset_closedBall)
  apply Subset.trans _ (koebe_quarter' ((iterate_entire c k).mono (subset_univ _)) g)
  intro z l
  apply mem_ball.mpr
  linarith only [h.close,mem_closedBall.mp l,p,mul_le_mul_of_nonneg_left h.lower p.le,
    dist_triangle_right z ((quad c)^[k] x) y]

end WideFlat

end
end MandelbrotArea.Periods.Surgery
