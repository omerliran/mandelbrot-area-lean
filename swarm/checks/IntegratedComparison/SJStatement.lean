import Mathlib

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

namespace MandelbrotArea.Comparison
open Set MeasureTheory
open scoped Topology Real

def annulus (r : ℝ) : Set ℂ := {z | ‖z‖ ∈ Ioo (r/2) 4}

def Profile (r : ℝ) (W : ℂ → ℝ) (M : ℝ) : Prop :=
  IntegrableOn W (annulus r) ∧
  (∀ᵐ z ∂volume.restrict (annulus r), 0 ≤ W z) ∧
  (∫ z in annulus r, W z) ≤ M

def PolarAC (h : ℂ ≃ₜ ℂ) (r : ℝ) : Prop :=
  (∀ᵐ s ∂volume.restrict (Ioo (r/2) 4),
    AbsolutelyContinuousOnInterval (fun t ↦ h (circleMap 0 s t)) (-π) π) ∧
  (∀ᵐ t ∂volume.restrict (Ioo (-π) π),
    AbsolutelyContinuousOnInterval (fun s ↦ h (circleMap 0 s t)) (r/2) 4)

def ImplicitDistortion (h : ℂ ≃ₜ ℂ) (r : ℝ) (κ : ℂ → ℝ) : Prop :=
  ∀ᵐ z ∂volume.restrict (annulus r), ∃ (F : ℂ × ℂ → ℂ) (a : ℂ),
    (∀ᶠ w in 𝓝 z, F (h w,w) = 0) ∧ DifferentiableAt ℝ F (h z,z) ∧
    HasDerivAt (fun t ↦ F (t,z)) a (h z) ∧ a ≠ 0 ∧
    let T := fderiv ℝ (fun w ↦ F (h z,w)) z
    ‖T‖^2 ≤ κ z * |T.det|

end MandelbrotArea.Comparison

def SJGoal.stmt : Prop :=
  (∀ (I : Finset ℕ) (P m t a : ℕ → ℝ) (L C y : ℝ),
  0 < L → 0 ≤ C → (∀ j ∈ I, L ≤ P j) →
  (∀ j ∈ I, P j * (a j)^2 = 1024 * m j * t j) →
  (∑ j ∈ I, (m j)^2) ≤ C →
  (∑ j ∈ I, (t j)^2) + y^2 ≤ 1024^2 →
  1024 - y ≤ 2048 * (∑ j ∈ I, (a j)^2) →
  L * (∑ j ∈ I, P j * (a j)^2) ≤ 2^42 * C ∧
    ∀ (h : ℂ ≃ₜ ℂ) (r A B : ℝ) (W : ℕ → ℂ → ℝ) (x : ℂ) (U : Set ℂ),
      0 < r → r ≤ 1 → 0 ≤ A → 0 ≤ B →
      (∀ j ∈ I, MandelbrotArea.Comparison.Profile r (W j) (A * L * (a j)^2)) →
      MandelbrotArea.Comparison.PolarAC h r →
      MandelbrotArea.Comparison.ImplicitDistortion h r (fun z ↦ B + ∑ j ∈ I, P j * W j z) →
      ‖x‖ ≤ 2 → Set.MapsTo h (Metric.ball 0 r) U → MeasureTheory.volume U ≠ ⊤ →
      dist (h x) (h 0)^2 * Real.pi ≤
        Real.exp (4 * Real.pi * (1 + 1/Real.pi)^2 / r^2 * (16*Real.pi*B + A*(2^42*C))) *
          MeasureTheory.volume.real U)
