module
public import P.M27534

public section

namespace w439130.w611278

open NumberField

private theorem w114873 {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have w044968 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, w467158⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, w869645, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, w759951⟩ := (w467158 Q).mp w869645
      have : Q.IsPrime := hQ.1
      have w307765 : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have w703124 : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 w307765
      exact w759951 (w703124.eq_of_le w044968.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (w044968.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have w261428 : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp w261428
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have w922698 : z - 1 = -y := by rw [← hyz]; ring
    rw [w922698]
    exact neg_mem hy
  · intro Q hQ w662433 hQP
    have w869645 : Q ∈ T := (w467158 Q).mpr ⟨⟨hQ, ⟨w662433.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ w869645)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem w614554 : w372423 := by
  intro w071065 w097063 w117243 w005204 F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, w477261⟩ := w005204 F L P hP j m hm hm1
  obtain ⟨s, w939158, hs1, w034466⟩ := w114873 (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := w071065 F L P m s hs1 w034466
  have w918140 : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply w117243 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have w351557 : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := w097063 F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [w477261, mul_comm s x]
    exact Ideal.mul_mem_mul hx w939158)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have w895881 : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact w351557 (by simpa using sub_mem w895881 w918140)

end w439130.w611278
