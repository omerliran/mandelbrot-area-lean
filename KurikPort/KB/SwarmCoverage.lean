module

public import KB.InfiniteCoverage
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# The frozen coverage target

This file places the verbatim public context of ScienceJournal's
[coverage goal](https://sciencejournal.ai/swarm/goal/goal:62348d4d1522560d5362aa0f931f47dcd4a29accb300e541b850188e957bd2fd/work)
inside a separate namespace. The project proves the estimate with
its canonical component center. The target asks for a witness in
each component. We identify the component sets and provide the
witness, including its positive critical period.
-/

@[expose] public section

namespace ScienceJournal

namespace MandelbrotArea

noncomputable def quad (c z : ℂ) := z ^ 2 + c

def M : Set ℂ := {c | ∃ R : ℝ, ∀ n : ℕ, ‖(quad c)^[n] 0‖ ≤ R}

/-- Finite expressions. Algebraic literals require a proof over the rationals.
There are no free variables or constructors for sums over infinite sets or limits. -/
inductive ClosedForm where
  | rational (q : ℚ)
  | algebraic (z : ℂ) (h : IsAlgebraic ℚ z)
  | pi
  | add (x y : ClosedForm)
  | sub (x y : ClosedForm)
  | mul (x y : ClosedForm)
  | div (x y : ClosedForm)
  | pow (x y : ClosedForm)
  | exp (x : ClosedForm)
  | log (x : ClosedForm)
  | sin (x : ClosedForm)
  | cos (x : ClosedForm)
  | gamma (x : ClosedForm)
  | zeta (x : ClosedForm)

noncomputable def ClosedForm.value : ClosedForm → ℂ
  | .rational q => q
  | .algebraic z _ => z
  | .pi => Real.pi
  | .add x y => x.value + y.value
  | .sub x y => x.value - y.value
  | .mul x y => x.value * y.value
  | .div x y => x.value / y.value
  | .pow x y => x.value ^ y.value
  | .exp x => Complex.exp x.value
  | .log x => Complex.log x.value
  | .sin x => Complex.sin x.value
  | .cos x => Complex.cos x.value
  | .gamma x => Complex.Gamma x.value
  | .zeta x => riemannZeta x.value

/-- Powers and logarithms use the principal branch. Exclude singular inputs. -/
def ClosedForm.valid : ClosedForm → Prop
  | .rational _ | .algebraic _ _ | .pi => True
  | .add x y | .sub x y | .mul x y => x.valid ∧ y.valid
  | .div x y => x.valid ∧ y.valid ∧ y.value ≠ 0
  | .pow x y => x.valid ∧ y.valid ∧ x.value ≠ 0
  | .exp x | .sin x | .cos x => x.valid
  | .log x => x.valid ∧ x.value ≠ 0
  | .gamma x => x.valid ∧ ∀ n : ℕ, x.value ≠ -(n : ℂ)
  | .zeta x => x.valid ∧ x.value ≠ 1

namespace Periods
open Set Filter MeasureTheory

/-- The two entries track the iterate and its derivative in the starting point. -/
noncomputable def orbit (c z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (z, 1)
  | n+1 =>
    let u := orbit c z n
    (quad c u.1, 2 * u.1 * u.2)

def test (q : ℕ) : Set ℂ :=
  {c | ∃ z, (orbit c z q).1 = z ∧ ‖(orbit c z q).2‖ < 1}

def attracting : Set ℂ := ⋃ q, test q

def exceptional : Set ℂ := M \ attracting

def components : Set (Set ℂ) := connectedComponentIn attracting '' attracting

/-- A center is a parameter at which the critical point itself is periodic. -/
def IsCenter (a : ℂ) : Prop := ∃ q : ℕ, 0 < q ∧ (quad a)^[q] 0 = 0

def Ample (c : ℂ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ s : Finset ↑components, s.card = n ∧
    ∀ U ∈ s, ∃ a ∈ U.val, IsCenter a ∧
      (dist c a)^2 * Real.pi ≤ K*n*volume.real U.val

namespace Renorm

def disk := Metric.ball (0:ℂ) 1

structure DiskMap (φ : ℂ → ℂ) (U : Set ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ φ disk
  bij : BijOn φ disk U
  openImage : ∀ A, IsOpen A → A ⊆ disk → IsOpen (φ '' A)

structure QuadraticLike (f : ℂ → ℂ) (U V : Set ℂ) : Prop where
  open_source : IsOpen U
  open_target : IsOpen V
  relatively_compact : IsCompact (closure U)
  inside : closure U ⊆ V
  analytic : AnalyticOnNhd ℂ f U
  maps : MapsTo f U V
  proper : ∀ K ⊆ V, IsCompact K → IsCompact (U ∩ f ⁻¹' K)
  degree_two : ∃ φ ψ : ℂ → ℂ, DiskMap φ U ∧ DiskMap ψ V ∧ φ 0 = 0 ∧
    ∀ z ∈ disk, f (φ z) = ψ (z^2)

def filled (f : ℂ → ℂ) (U : Set ℂ) :=
  {x : ℂ | ∀ n : ℕ, f^[n] x ∈ U}

/-- Return index n denotes period n+1. -/
def HasReturn (c : ℂ) (n : ℕ) :=
  ∃ U V, QuadraticLike ((quad c)^[n+1]) U V ∧ 0 ∈ filled ((quad c)^[n+1]) U

def InfiniteReturns (c : ℂ) := ∃ᶠ n : ℕ in atTop, HasReturn c n

end Renorm
end Periods
end MandelbrotArea

namespace MandelbrotArea.Periods

open Set Filter MeasureTheory

theorem returns_to_project {c : ℂ} (h : Renorm.InfiniteReturns c) :
    _root_.MandelbrotArea.Periods.Renorm.InfiniteReturns c := by
  apply Frequently.mono h
  rintro n ⟨U,V,H,h0⟩
  refine ⟨U,V,⟨H.open_source, H.open_target, H.relatively_compact, H.inside,
    H.analytic, H.maps, H.proper, ?_⟩,h0⟩
  obtain ⟨φ,ψ,f,g,e,s⟩ := H.degree_two
  exact ⟨φ,ψ,⟨f.analytic, f.bij, f.openImage⟩,⟨g.analytic, g.bij, g.openImage⟩,e,s⟩

theorem orbit_eq (c z : ℂ) (n : ℕ) :
    orbit c z n = _root_.MandelbrotArea.Periods.orbit c z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit, _root_.MandelbrotArea.Periods.orbit, ih]
    rfl

theorem components_eq : components = _root_.MandelbrotArea.Periods.components := by
  have h : attracting = _root_.MandelbrotArea.Periods.attracting := by
    unfold attracting _root_.MandelbrotArea.Periods.attracting
    congr 1
    funext q
    unfold test _root_.MandelbrotArea.Periods.test
    simp only [orbit_eq]
  unfold components _root_.MandelbrotArea.Periods.components
  rw [h]

theorem ample_of_project {c : ℂ} (h : _root_.MandelbrotArea.Periods.Ample c) : Ample c := by
  unfold Ample
  rw [components_eq]
  obtain ⟨K,hK,he⟩ := h
  refine ⟨K,hK,he.mono ?_⟩
  rintro n ⟨s,hs,hb⟩
  refine ⟨s,hs,fun U hU => ?_⟩
  let a := _root_.MandelbrotArea.Periods.central U
  have hmem := _root_.MandelbrotArea.Periods.center_mem (_root_.MandelbrotArea.Periods.central U)
  rw [_root_.MandelbrotArea.Periods.central_spec] at hmem
  refine ⟨a.val,hmem,?_,hb U hU⟩
  obtain ⟨q,hq⟩ := a.property
  exact ⟨q+1,Nat.succ_pos _,(_root_.MandelbrotArea.Periods.zero_start _ _).trans hq⟩

end MandelbrotArea.Periods

theorem coverage : ∀ c : ℂ, MandelbrotArea.Periods.Renorm.InfiniteReturns c →
  MandelbrotArea.Periods.Ample c := by
  intro c h
  exact MandelbrotArea.Periods.ample_of_project
    (_root_.MandelbrotArea.Periods.Renorm.Coverage.infinite_returns_coverage c
      (MandelbrotArea.Periods.returns_to_project h))

theorem infinite_returns_null :
    MeasureTheory.volume {c : ℂ | MandelbrotArea.Periods.Renorm.InfiniteReturns c} = 0 :=
  MeasureTheory.measure_mono_null (fun _ h => MandelbrotArea.Periods.returns_to_project h)
    _root_.MandelbrotArea.Periods.Renorm.Coverage.infinite_returns_null

end ScienceJournal
