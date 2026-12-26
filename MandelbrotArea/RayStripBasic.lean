module

public import MandelbrotArea.SlitFoldUnique

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A strip along a marked ray with a local bypass
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}
  {ξ : C(I,ℂ)} {P Q : ℂ ≃ₜ ℂ} {M : Set ℂ}
 {u₀ t₀ j₀ i₀ : ℕ}  {a₁ a₂ : C(ℝ,ℂ)} {β : ℕ → C(ℝ,ℂ)} {s₁ s₂ t₁ t₂ : ℝ}
  {X Y Z : Set C(I,ℂ)} {ρ τ : C(I,ℂ)} {a' b' : ℂ}
  {α : C(ℝ,ℂ)} {D₁ D₂ : C(ℂ,ℂ)} {A₀ A₁ : I × I → ℂ} {v w : I}
  {C₀ C₁ : ℝ × ℝ → ℂ} {ε : ℝ} {B₀ B₁ : C(Icc (0:ℝ) ε, C(I,ℂ))}

/-- An open strip in coordinates. The missing boundary centers
represent a finite mark and the escaping end, respectively. -/
@[expose] public def band (L : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 L ×ˢ Ioo (-L) L

/-- A chart for a marked access. The extra point (0,0) only
carries a continuity requirement. -/
public structure RayChart (M : Set ℂ) (α : C(ℝ,ℂ)) (L : ℝ)
    (C₀ : ℝ × ℝ → ℂ) : Prop where
  pos : 0 < L
  cont : ContinuousOn C₀ (insert (0,0) (band L))
  start : C₀ (0,0) = α 0
  escape : Tendsto (fun z => ‖C₀ z‖) (𝓝[band L] (L,0)) atTop
  free : MapsTo C₀ (band L) Mᶜ
  inj : InjOn C₀ (band L)
  region : ∀ W ⊆ band L, IsOpen W → IsOpen (C₀ '' W)
  line : ∃ θ : ℝ → ℝ, ContinuousOn θ (Ici 0) ∧ θ 0 = 0 ∧
    θ '' Ioi 0 = Ioo 0 L ∧
    ∀ t > 0, C₀ (θ t,0) = α t

/-- Bypass the initial part of the ray. The paths avoid the marks
and the open ray for every positive radius and collapse to the
initial mark at radius zero. -/
public structure Bypass (M : Set ℂ) (α : C(ℝ,ℂ)) (C₀ : ℝ × ℝ → ℂ)
    (ε : ℝ) (B₀ : C(Icc (0:ℝ) ε, C(I,ℂ))) : Prop where
  left : ∀ r, B₀ r 0 = C₀ (r.val,-r.val)
  right : ∀ r, B₀ r 1 = C₀ (r.val,r.val)
  zero : ∀ r, r.val = 0 → ∀ t, B₀ r t = α 0
  free : ∀ r, 0 < r.val → ∀ t, B₀ r t ∉ M ∧ B₀ r t ∉ slit α

/-- A marked ray with an open strip and a bypass at its finite end. -/
@[expose] public def Ribbon (M : Set ℂ) (α : C(ℝ,ℂ)) : Prop :=
  FromMark M α ∧ ∃ L C₀, RayChart M α L C₀ ∧
    ∃ ε, 0 < ε ∧ ε < L ∧ ∃ B₀, Bypass M α C₀ ε B₀

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
