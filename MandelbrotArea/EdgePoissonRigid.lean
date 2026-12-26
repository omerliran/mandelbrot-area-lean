module

public import MandelbrotArea.EdgePoissonBasic

/-!
# Constancy from a continuous extension of the modulus
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

variable {U W : Set ℂ} {f : ℂ → ℂ} {h₁ : ℂ → ℝ}

/-- If both extrema occur outside U, they have the same value and
every point of U is a maximum. -/
private lemma scalar_extreme (s : U.Nonempty) (c : IsCompact W) (j : U ⊆ W)
    (l : ContinuousOn h₁ W) (r : ∀ z ∈ W, z ∉ U → h₁ z = 1) :
    ∃ z ∈ U, IsMaxOn h₁ U z ∨ IsMinOn h₁ U z := by
  obtain ⟨x,hx,top⟩ := c.exists_isMaxOn (s.mono j) l
  by_cases i : x ∈ U
  · exact ⟨x,i,Or.inl (fun _ h ↦ top (j h))⟩
  obtain ⟨y,hy,bot⟩ := c.exists_isMinOn (s.mono j) l
  by_cases k : y ∈ U
  · exact ⟨y,k,Or.inr (fun _ h ↦ bot (j h))⟩
  obtain ⟨z,hz⟩ := s
  have eq : h₁ x = h₁ y := (r x hx i).trans (r y hy k).symm
  exact ⟨z,hz,Or.inl (fun _ h ↦ (top (j h)).trans (eq.trans_le (bot (j hz))))⟩

/-- The boundary condition concerns only the real modulus. Neither a
boundary value nor a boundary argument for f is needed. -/
public theorem norm_rigid (d : IsOpen U) (s : IsConnected U) (c : IsCompact W)
    (j : U ⊆ W) (a : AnalyticOnNhd ℂ f U) (n : ∀ z ∈ U, f z ≠ 0)
    (l : ContinuousOn h₁ W) (e : ∀ z ∈ U, h₁ z = ‖f z‖)
    (r : ∀ z ∈ W, z ∉ U → h₁ z = 1) :
    ∃ b : ℂ, ∀ z ∈ U, f z = b := by
  obtain ⟨x,i,extreme⟩ := scalar_extreme s.nonempty c j l r
  have diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y :=
    (d.eventually_mem i).mono fun y h ↦ (a y h).differentiableAt
  have constant : ∀ᶠ y in 𝓝 x, f y = f x := by
    rcases extreme with top|bot
    · apply Complex.eventually_eq_of_isLocalMax_norm diff
      filter_upwards [d.eventually_mem i] with y h
      exact (e y h).symm.trans_le ((top h).trans_eq (e x i))
    refine (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm diff ?_).resolve_right (n x i)
    filter_upwards [d.eventually_mem i] with y h
    exact (e x i).symm.trans_le ((bot h).trans_eq (e y h))
  have eq : EqOn f (fun _ ↦ f x) U :=
    a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const s.isPreconnected i constant
  exact ⟨f x,fun _ h ↦ eq h⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
