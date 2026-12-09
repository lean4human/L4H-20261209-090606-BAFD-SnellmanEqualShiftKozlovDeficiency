-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Kozlov.EqualShiftDivisibility

open D5.S3.Combinatorics.Kozlov

private theorem snellmanVectors_eq (n : ℕ) : snellmanVectors n = SnF n := by
  have families_eq :
      {D : Finset (Finset (Fin n)) | snellmanIsProper D} =
        {D : Finset (Finset (Fin n)) | IsComplex D} := by
    apply Set.ext
    intro D
    change snellmanIsProper D ↔ IsComplex D
    constructor
    · rintro ⟨hdown, hempty, hsingle⟩
      exact ⟨hdown, hempty, hsingle⟩
    · intro h
      exact ⟨h.down, h.empty_mem, h.singleton_mem⟩
  change snellmanFVector '' {D : Finset (Finset (Fin n)) | snellmanIsProper D} =
    snellmanFVector '' {D : Finset (Finset (Fin n)) | IsComplex D}
  rw [families_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn A L hA hL
  apply equal_shift_kozlov_deficiency_divisible n hn A L
  · simpa only [AgreesOnPositiveRanks, snellmanProperSumset, snellmanVectors_eq,
      properSumset, sumTuple] using hA
  · simpa only [AgreesOnPositiveRanks, snellmanDilateLattice, snellmanKozlovSimplex,
      snellmanVectors_eq, dilateLattice, realVectors, realVector, castIntVector] using hL
