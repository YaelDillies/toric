module

public import Mathlib.RingTheory.HopfAlgebra.Diagonalizable

public section

open MonoidAlgebra

universe u

namespace HopfAlgebra
variable {R : Type*} {A : Type u} [CommRing R] [CommSemiring A] [Bialgebra R A]

/-- A commutative diagonalizable bialgebra is isomorphic to the group algebra of a commutative
group. -/
lemma IsDiagonalizable.exists_commGroup [IsDiagonalizable R A] :
    ∃ (G : Type u) (_ : CommGroup G), Nonempty (A ≃ₐc[R] R[G]) := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton A := (algebraMap R A).codomain_trivial
    exact ⟨PUnit, inferInstance, ⟨(BialgEquiv.ofBijective (Bialgebra.counitBialgHom R A)
      ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩).trans
        (bialgEquivOfSubsingleton PUnit).symm⟩⟩
  obtain ⟨G, _, ⟨e⟩⟩ := IsDiagonalizable.exists_iso R A
  refine ⟨G, { mul_comm a b := of_injective (R := R) ?_ }, ⟨e⟩⟩
  apply e.symm.injective
  simp only [map_mul, mul_comm]

end HopfAlgebra
