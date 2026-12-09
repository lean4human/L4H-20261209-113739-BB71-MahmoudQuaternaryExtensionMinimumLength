import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Bounds.Defs

open scoped BigOperators

abbrev MahmoudQuaternary.F4 := GaloisField 2 2
abbrev MahmoudQuaternary.Label := MahmoudQuaternary.F4 × MahmoudQuaternary.F4
abbrev MahmoudQuaternary.Word (n : ℕ) := Fin n → MahmoudQuaternary.Label

open MahmoudQuaternary

/-- The trace-symplectic form, with the prime-field trace embedded in F₄. -/
noncomputable def MahmoudQuaternary.traceSymplectic {n : ℕ} (u v : Word n) : F4 :=
  let s := ∑ i : Fin n, ((u i).1 * (v i).2 - (v i).1 * (u i).2)
  s + s ^ 2

def MahmoudQuaternary.selfOrthogonal {n : ℕ} (C : AddSubgroup (Word n)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, traceSymplectic u v = 0

/-- Hamming weight counts nonzero labels in F₄². -/
noncomputable def MahmoudQuaternary.weight {n : ℕ} (u : Word n) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n => u i ≠ 0).card

noncomputable def MahmoudQuaternary.matrixAct (M : Matrix (Fin 2) (Fin 2) F4) (v : Label) : Label :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

/-- Definition 2.3 with the symplectic coordinate maps of Definition 2.1. -/
def MahmoudQuaternary.QEP (n : ℕ) : Prop :=
  ∀ C D : AddSubgroup (Word n), selfOrthogonal C → selfOrthogonal D →
    ∀ f : C ≃+ D, (∀ u : C, weight (f u : Word n) = weight (u : Word n)) →
      ∃ π : Equiv.Perm (Fin n), ∃ τ : Fin n → Matrix (Fin 2) (Fin 2) F4,
        (∀ i, (τ i).det = 1) ∧
          ∀ (u : C) (i : Fin n), (f u : Word n) i = matrixAct (τ i) (u.val (π.symm i))

/-- The version allowing all additive automorphisms of the label alphabet at each coordinate. -/
def MahmoudQuaternary.QEPAdd (n : ℕ) : Prop :=
  ∀ C D : AddSubgroup (Word n), selfOrthogonal C → selfOrthogonal D →
    ∀ f : C ≃+ D, (∀ u : C, weight (f u : Word n) = weight (u : Word n)) →
      ∃ π : Equiv.Perm (Fin n), ∃ τ : Fin n → (Label ≃+ Label),
        ∀ (u : C) (i : Fin n), (f u : Word n) i = τ i (u.val (π.symm i))

/-- The q = 4 case of the least-length expectation in Mahmoud, §6.2, item 2. -/
def wishpool_target_prop : Prop :=
  IsLeast {n : ℕ | 1 ≤ n ∧ ¬ MahmoudQuaternary.QEP n} 5 ∨
    IsLeast {n : ℕ | 1 ≤ n ∧ ¬ MahmoudQuaternary.QEPAdd n} 5
