import TwoBand.Calibration.ReverseRows

/-!
A standalone use of simultaneous subspace avoidance. The application
has no height, number field, matrix or transfer hypotheses. Use the same
two small integers to satisfy a constraint modulo 5 and another modulo 7.
-/

namespace TwoBand.Calibration

open scoped Classical
set_option autoImplicit false

private def smallField : Bool → Type
  | false => ZMod 5
  | true => ZMod 7

private instance (i : Bool) : Field (smallField i) := by
  cases i
  · haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact inferInstanceAs (Field (ZMod 5))
  · haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact inferInstanceAs (Field (ZMod 7))

/-- For any two forbidden lines through zero, one modulo 5 and one
modulo 7, a vector from the three-by-three grid avoids both. -/
theorem avoid_two_lines (U : Submodule (ZMod 5) (Fin 2 → ZMod 5))
    (V : Submodule (ZMod 7) (Fin 2 → ZMod 7))
    (hu : U ≠ ⊤) (hv : V ≠ ⊤) :
    ∃ x : Fin 2 → Fin 3, (fun i => ((x i).val : ZMod 5)) ∉ U ∧
      (fun i => ((x i).val : ZMod 7)) ∉ V := by
  let f (i : Bool) (x : Fin 3) : smallField i := x.val
  let W : ∀ i, Submodule (smallField i) (Fin 2 → smallField i)
    | false => U
    | true => V
  have hf (i : Bool) : Function.Injective (f i) := by
    cases i
    · change Function.Injective (fun x : Fin 3 => (x.val : ZMod 5))
      intro a b h
      exact Fin.ext (((CharP.natCast_eq_natCast (ZMod 5) 5).mp h).eq_of_lt_of_lt
        (by omega) (by omega))
    · change Function.Injective (fun x : Fin 3 => (x.val : ZMod 7))
      intro a b h
      exact Fin.ext (((CharP.natCast_eq_natCast (ZMod 7) 7).mp h).eq_of_lt_of_lt
        (by omega) (by omega))
  obtain ⟨x,hx⟩ := grid_avoid f hf (by decide) W
  exact ⟨x,hx false hu,hx true hv⟩

end TwoBand.Calibration
