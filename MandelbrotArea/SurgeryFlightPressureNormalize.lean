module

public import MandelbrotArea.SurgeryFlightPressureAdapt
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
# Constructing a normalized chart at a strong first entry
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

public theorem normalize (d : 0 < δ) (a : 0 < α) (e : 0 < θ)
    (b : 0 < A) (m : 1 ≤ T) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ} {k n : ℕ} {R : ℝ} {g : ℂ → ℂ},
      InfiniteReturns c → n ≤ k → ‖critical k c‖ ≤ R → R ≤ T*‖critical k c‖ →
      Diameter.Window c 0 n n R δ g →
      α ≤ ‖dyn c n‖*‖critical k c‖ → ‖dyn c n‖*‖critical k c‖ ≤ A →
      θ ≤ ‖dyn c (n+1)‖ → (∀ i < n, R ≤ ‖critical i c‖) →
      ∃ G p v, Marker c k n G p v K ∧ ‖v‖*‖critical k c‖ = R := by
  obtain ⟨K,j,H⟩ := adapt d a e b m
  refine ⟨K,j,?_⟩
  intro c k n R g s l o r W q t f L
  let u := critical k c
  let p := Gap.coord 0 R (critical n c)
  let G := fun y ↦ (g y-c)/u^2
  let v := (R:ℂ)/u
  have u₀ : u ≠ 0 := s.no_center k
  have u₁ : 0 < ‖u‖ := norm_pos_iff.mpr u₀
  have w : ‖p‖ ≤ 1-δ := Diameter.coordinate W.chart.pos W.endpt
  have z : G p = 0 := by
    unfold G p
    rw [W.base,Nat.sub_self,show critical 0 c = c by rfl,sub_self,zero_div]
  have y : ‖v‖*‖u‖ = R := by
    rw [show v = (R:ℂ)/u by rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg W.chart.pos.le,
      div_mul_cancel₀ _ u₁.ne']
  have y₁ : 1 ≤ ‖v‖ := le_of_mul_le_mul_right (by rw [one_mul,y];exact o) u₁
  have y₂ : ‖v‖ ≤ T := le_of_mul_le_mul_right (by rw [y];exact r) u₁
  have Y : AnalyticOnNhd ℂ G (ball 0 1) :=
    fun _ m ↦ ((W.chart.ana _ m).sub analyticAt_const).div_const
  have I : InjOn G (ball 0 1) := by
    intro x i y j h
    exact W.chart.inj i j (sub_left_inj.mp ((div_left_inj' (pow_ne_zero 2 u₀)).mp h))
  have Z : ‖dyn c n‖*‖u‖*‖deriv G p‖ = ‖v‖ := by
    have p₀ : p ∈ Renorm.disk := mem_ball_zero_iff.mpr (by linarith only [w,d])
    have D : deriv G p = deriv g p/u^2 :=
      (((W.chart.ana _ p₀).differentiableAt.hasDerivAt.sub_const c).div_const (u^2)).deriv
    have E : ‖dyn c n‖*‖deriv g p‖ = R := by
      have C := W.slope d le_rfl
      rwa [Nat.sub_self,show dyn c 0 = 1 by rfl,norm_one,mul_one] at C
    rw [D,norm_div,norm_pow]
    field_simp
    linarith only [E,y]
  obtain ⟨F,J,B,C⟩ := H Y I w z q t y₁ y₂ Z
  refine ⟨G,p,v,⟨l,F,J,z,y₁,B,C.trans (mul_le_mul_of_nonneg_left f F.pos.le),?_,?_⟩,y⟩
  · intro y h
    change (quad c)^[n] (c+u^2*((g y-c)/u^2)) = u*((R:ℂ)/u)*y
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 u₀),add_sub_cancel,W.chart.solves _ h,
      zero_add,mul_div_cancel₀ _ u₀]
  intro i h
  rw [mul_comm,y]
  exact L i h

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
