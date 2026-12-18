/-
Adapted from OpenAI's Single-fold Diophantine representations,
lean/OAI/NumberTheory/SingleFold/EllipticHeight.lean (Apache 2.0).
See LICENSE and SOURCE.md in this directory. Modified imports, module
boundaries and proof scripts for the Lean 4.35 port.
-/
module

public import MandelbrotArea.SingleFold.LocalDescent
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section
set_option autoImplicit false

namespace OAI

namespace SingleFold.CurveHeight
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -25, 0⟩

instance : E.IsElliptic := by
  constructor
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma E_equation {x y : ℚ} (h : E.Nonsingular x y) : y ^ 2 = x ^ 3 - 25*x := by
  simpa [WeierstrassCurve.Affine.equation_iff, E, sub_eq_add_neg] using h.1

@[simp] lemma E_negY (x y : ℚ) : E.negY x y = -y := by simp []

noncomputable def naiveHeight (P : E.Point) : ℝ := Height.logHeight P.xRep

theorem approximate_parallelogram :
    ∃ C : ℝ, ∀ P Q : E.Point,
      |naiveHeight (P+Q) + naiveHeight (P-Q) -
        2*(naiveHeight P+naiveHeight Q)| ≤ C :=
  by simpa only [Point.naiveHeight_eq_logHeight, naiveHeight] using
    WeierstrassCurve.Affine.approx_parallelogram_law E

end SingleFold.CurveHeight

end OAI
