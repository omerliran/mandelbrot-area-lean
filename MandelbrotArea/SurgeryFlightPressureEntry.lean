module

public import MandelbrotArea.SurgeryFlightPressureNormalize
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A strong inverse chart at every prescribed scale
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power

public theorem entry (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {k : ℕ}, InfiniteReturns c → Shielded c k B →
      ∃ n G p v, Marker c k n G p v K ∧
        ∀ i, ‖critical i c‖ ≤ T*‖critical k c‖ → n ≤ i := by
  have t₀ : 1 ≤ T+1 := by linarith only [t]
  have t₁ := one_pos.trans_le t₀
  obtain ⟨δ,θ,N,d,e,W⟩ := Diameter.book b t₀
  obtain ⟨α,a,_,Y⟩ := Extension.base b
  obtain ⟨K,j,H⟩ := normalize d (show 0 < θ/(4*(T+1)) by positivity) e
    (show 0 < 32*(T+1)/α^2 by positivity) (show 1 ≤ 2*(T+1) by linarith only [t])
  refine ⟨K,j,?_⟩
  intro c k s h
  obtain ⟨R,Q⟩ := W s h
  have q := norm_pos_iff.mpr (s.no_center k)
  have w : T*‖critical k c‖ < R := by linarith only [Q.field.lower,q]
  have r : ‖critical k c‖ < R := lt_of_le_of_lt
    (le_mul_of_one_le_left q.le t) w
  have U : ∃ i, ‖critical i c‖ < R := ⟨k,r⟩
  let n := Nat.find U
  have l : n ≤ k := Nat.find_min' U r
  have L (i) (m : i < n) : R ≤ ‖critical i c‖ :=
    le_of_not_gt (Nat.find_min U m)
  obtain ⟨m,⟨u,o,_⟩,_⟩ := Q.assigned l (Nat.find_spec U)
  obtain ⟨_,g,V⟩ := Diameter.mem_anchors.mp u
  have E := V.endpt
  rw [dist_zero_right] at E
  have Z : m = n := le_antisymm o.1 (Nat.find_min' U (by
    linarith only [E,mul_pos d Q.field.pos] : ‖critical m c‖ < R))
  subst m
  obtain ⟨r₀,r₁⟩ := Q.anchor_rates (Y s.exceptional_mem.2 h) a t₁ u
  obtain ⟨G,p,v,F,_⟩ := H s l r.le Q.field.upper V r₀ r₁ (Q.strong _ u).le L
  exact ⟨n,G,p,v,F,fun _ z ↦ Nat.find_min' U (z.trans_lt w)⟩

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
