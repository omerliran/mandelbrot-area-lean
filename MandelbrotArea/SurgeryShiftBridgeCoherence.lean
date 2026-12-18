module

public import MandelbrotArea.SurgeryShiftBridgeSmall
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
# Coherence of the moving logarithms with an arbitrary anchor distance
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

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Blocks
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

variable {m₀ : MeetingAt}

@[expose] public def mesh (M H T : ℝ) := 1/(T * fee M H * (fee M H + 1))

public lemma mesh_pos (a : 0 ≤ M) (b : 0 < T) (H : ℝ) : 0 < mesh M H T := by
  unfold mesh
  have t := one_pos.trans (fee_large (H:=H) a)
  positivity

@[expose] public def Displaced (m : MeetingAt) (T : ℝ) :=
  dist m.c (m.Q m.c) ≤ T * dist (m.g m.c) (m.Q m.c)

@[expose] public def Anchored (m : MeetingAt) (T : ℝ) :=
  ∃ Y, Track m Y ∧ dist (Y m.c) (m.Q m.c) ≤ T * dist (m.g m.c) (m.Q m.c)

public lemma Displaced.anchored (u : Displaced m₀ T) : Anchored m₀ T :=
  ⟨id,Or.inl rfl,u⟩

namespace Branch
variable (hY : Branch m₀ M Y F)
include hY

public lemma at_zero (a : All m₀ M) (b : 0 < T) (u : Anchored m₀ T)
    (v : dist (exp (F m₀.c)) 1 ≤ (fee M m₀.H + 1)*mesh M m₀.H T) :
    dist (F m₀.c) 0 < 1/2 := by
  obtain ⟨Z,k,j⟩ := u
  obtain ⟨G,t⟩ := a Z k
  have r := (norm_nonneg _).trans (hY.bound _ m₀.center)
  have o := one_pos.trans (fee_large (H:=m₀.H) r)
  have e : T*fee M m₀.H * dist (exp (F m₀.c)) 1 ≤ 1 :=
    (mul_le_mul_of_nonneg_left v (mul_pos b o).le).trans_eq
      (by unfold mesh;field_simp)
  apply hY.away t
  rw [← hY.weight m₀.center] at j
  linarith only [mul_le_mul_of_nonneg_left j o.le,
    mul_le_mul_of_nonneg_right e (dist_nonneg (x:=Y m₀.c) (y:=m₀.Q m₀.c))]

public lemma match_logs (hZ : Branch m₀ M Z G) (a : All m₀ M) (b : 0 < T) (u : Anchored m₀ T)
    (v : dist (exp (F m₀.c)) (exp (G m₀.c)) < mesh M m₀.H T) :
    dist (F m₀.c) (G m₀.c) ≤ 1 := by
  have r := (norm_nonneg _).trans (hY.bound _ m₀.center)
  have o := one_pos.trans (fee_large (H:=m₀.H) r)
  rcases le_or_gt (dist (exp (G m₀.c)) 1) (fee M m₀.H*mesh M m₀.H T) with t|t
  · have g := hY.at_zero a b u (by
      linarith only [v,t,dist_triangle (exp (F m₀.c)) (exp (G m₀.c)) 1])
    have k := hZ.at_zero a b u (by linarith only [t,mesh_pos r b m₀.H])
    linarith only [g,k,dist_triangle_right (F m₀.c) (G m₀.c) 0]
  have h : fee M m₀.H * dist (Y m₀.c) (Z m₀.c) ≤ dist (Y m₀.c) (m₀.Q m₀.c) := by
    have d := (mul_lt_mul_of_pos_left v o).trans t
    apply le_of_mul_le_mul_left _ ((mul_nonneg o.le dist_nonneg).trans_lt d)
    linarith only [mul_le_mul_of_nonneg_right d.le
      (dist_nonneg (x:=Y m₀.c) (y:=m₀.Q m₀.c)),
      congrArg (fun w : ℝ ↦ fee M m₀.H * w) (hY.transfer hZ m₀.center)]
  linarith only [hY.near hZ h]

end Branch

end ShiftBridge

end
end MandelbrotArea.Periods.Surgery
