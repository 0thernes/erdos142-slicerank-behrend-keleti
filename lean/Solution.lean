import SliceRankBehrendChasm

namespace Challenge

open SliceRankBehrendChasm.CyclicSliceRank
open SliceRankBehrendChasm.BehrendKeleti

theorem universal_cyclic_full_slice_rank :
    (∀ {F : Type} (K : FieldOps F) (h : Nat)
      (D : SliceDecomp K (2 * h + 1) (cyclic3APTensor K (2 * h + 1))),
      2 * h + 1 ≤ D.r1 + D.r2 + D.r3) ∧
    (egBound 3 3 = 30 ∧ egBound 3 4 = 45 ∧ 45 < 3 ^ 4 ∧
     egBound 5 2 = 18 ∧ 18 < 5 ^ 2 ∧ egBound 7 2 = 45 ∧ 45 < 7 ^ 2) := by
  exact ⟨fun K h D => cyclic_3ap_tensor_full_slice_rank K h D,
         ⟨eg_onset_certified.2.2.1, eg_onset_certified.2.2.2.1, eg_onset_certified.2.2.2.2.1,
          eg_onset_certified.2.2.2.2.2.2.1, eg_onset_certified.2.2.2.2.2.2.2.1,
          eg_onset_certified.2.2.2.2.2.2.2.2.2.1, eg_onset_certified.2.2.2.2.2.2.2.2.2.2.1⟩⟩

theorem behrend_keleti_and_spectral_flip :
    (∀ {a b c : List Int} {R : Int},
      normSq a = R → normSq b = R → normSq c = R → IsCoord3AP a b c → a ≠ c → False) ∧
    (∀ (S : Nat) (x : Nat → Rat),
      (rsum x S) * (rsum x S) ≤ (S : Rat) * rsum (fun i => x i * x i) S) ∧
    (cyclicEnergy (cantorElems 3) 14 = 314 ∧ isSuperRandom 314 14 8 = false ∧
     cyclicEnergy (cantorElems 4) 41 = 1840 ∧ isSuperRandom 1840 41 16 = true) := by
  exact ⟨fun ha hb hc h3 hne => behrend_sphere_3ap_free ha hb hc h3 hne,
         fun S x => keleti_sqrt_S_penalty S x,
         ⟨cantor_energy_spectral_flip.2.1, cantor_energy_spectral_flip.2.2.1,
          cantor_energy_spectral_flip.2.2.2.2.1, cantor_energy_spectral_flip.2.2.2.2.2.1⟩⟩

end Challenge
