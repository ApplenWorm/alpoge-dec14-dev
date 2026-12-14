module
public import P.M51912
public import P.M12659

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open w351061 MvPolynomial w639649
private theorem w118372 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 * (g + 2) ^ (g + 2) ≤ G' g := by
  have hle : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 b))
  have h2 : G (G g) ≤ G' g :=
    (h.1.1.monotone_iterate_of_le_map (hle g) (by norm_num : 2 ≤ 99)).trans (h.2 g)
  have hA : (g + 2) ^ (g + 2) ≤ G g := h.1.2 g
  have hB : (G g + 2) ^ 2 ≤ G (G g) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (h.1.2 (G g))
  nlinarith

private theorem w797177 {τ R : Type} [Fintype τ] [CommSemiring R] {P : MvPolynomial τ R}
    {g : ℕ} (h : P.totalDegree ≤ g) : P.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  let e : (τ → Fin (g + 1)) → τ →₀ ℕ := fun α => Finsupp.equivFunOnFinite.symm fun s => α s
  calc P.support.card ≤ (Finset.univ.image e).card := Finset.card_le_card fun m hm =>
        Finset.mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le
          ((w174523 m s).trans ((le_totalDegree hm).trans h))⟩,
          Finset.mem_univ _, by ext s; simp [e]⟩
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = (g + 1) ^ Fintype.card τ := by simp

private theorem w004164 {τ σ F : Type} [Field F] (f : τ → σ) (m : τ →₀ ℕ) (a : F) :
    C a * (aeval (fun s => X (f s)) (monomial m (1 : ℤ)) : MvPolynomial σ F) =
      rename f (monomial m a) := by
  rw [aeval_monomial, map_one, one_mul, rename_monomial, monomial_eq, Finsupp.prod_mapDomain_index
    (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

private theorem w269752 {σ F : Type} [Fintype σ] [Field F] [CharZero F]
    (S : v750023 σ) (c : S.γ → F) (t : σ → F) {g b : ℕ} (hb : g + 2 * (g * g) ≤ b)
    (hS : S.v074912 g) (w552858 : S.w588642 c t) (hE : w536890 g (S.v456095 c t)) :
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 b ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
      (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card) := by
  classical
  obtain ⟨H, w152520, w954584, w387121⟩ := hE
  have hinj : Function.Injective (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) :=
    Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩
  set K := rename (Sum.map (Subtype.val : S.U → S.γ) (Subtype.val : S.T → σ)) H with w423438
  have hK : v992012 g K := (w616258 hinj).2 w954584
  have hK0 : K ≠ 0 := fun h => w152520 (rename_injective _ hinj (h.trans (map_zero _).symm))
  have w845572 : aeval (Sum.elim c t) K = 0 := by
    rw [w423438, aeval_rename, Sum.elim_comp_map]
    exact w387121
  have hKU : ∀ u ∉ S.U, pderiv (Sum.inl u) K = 0 := fun u hu => w981588
    (by rintro (a | a) h; exacts [hu (Sum.inl_injective h ▸ a.2), Sum.inr_ne_inl h]) H
  have w040200 : ∀ l ∉ S.T, pderiv (Sum.inr l) K = 0 := fun l hl => w981588
    (by rintro (a | a) h; exacts [Sum.inl_ne_inr h, hl (Sum.inr_injective h ▸ a.2)]) H
  have w098709 : ∀ ℓ : List (S.γ ⊕ σ), w189505 ℓ K ≠ 0 → v992012 (g + g * g) (w189505 ℓ K) :=
    fun ℓ h => w586498 (Nat.add_le_add_left (Nat.mul_le_mul_left _
      ((w284475 h).trans hK.1)) _) (w890809 hK hK.1 ℓ)
  by_cases hμ : (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0
  ·
    obtain ⟨ℓ, w363424, w679150⟩ := w680063 hK0
    have w211270 : ((w189505 (ℓ.map Sum.inr) K).vars : Set (S.γ ⊕ σ)) ⊆ Set.range Sum.inl := by
      rintro (u | s) w573381
      · exact ⟨u, rfl⟩
      · exact absurd (w679150 s) (w414864 (Finset.mem_coe.1 w573381))
    obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range _ Sum.inl Sum.inl_injective w211270
    have hqb : v992012 (g + g * g) q :=
      (w616258 Sum.inl_injective).1 (hq ▸ w098709 _ w363424)
    have w577688 : q.totalDegree ≤ g := by
      rw [← w956533 Sum.inl_injective, hq]
      exact (w693954 _ _).trans hK.1
    have w190203 : q ≠ 0 := by
      rintro rfl
      rw [map_zero] at hq
      exact w363424 hq.symm
    have w908310 : ∀ u ∉ S.U, pderiv u q = 0 := fun u hu => rename_injective _ Sum.inl_injective (by
      rw [← pderiv_rename Sum.inl_injective, hq, w548024, hKU u hu, w991850,
        map_zero])
    have hqz : aeval c q = 0 := by
      have : aeval (Sum.elim c t) (w189505 (ℓ.map Sum.inr) K) = 0 := by
        rw [← w723645, w182636, hμ, w991850, map_zero]
      rwa [← hq, aeval_rename, Sum.elim_comp_inl] at this
    obtain ⟨w502832, a, ha, w628678⟩ := w653996 w190203
    obtain ⟨w336998, u, hu, hU', h0, h1⟩ := w836453 w908310 hqz (ℓ := w502832) (by
      rw [w628678, aeval_C]
      simpa using ha)
    have w307765 : w189505 w336998 q ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero] at h1
      exact h1 rfl
    have hQb : v992012 b (w189505 w336998 q) := w586498 (by
      have := Nat.mul_le_mul_left g ((w284475 w307765).trans w577688)
      omega) (w890809 hqb w577688 w336998)
    refine ⟨⟨S.γ, S.U.erase u, Function.update S.H u (w189505 w336998 q), S.T, S.R⟩, c,
      ⟨hS.1.trans (by omega), fun i => ?_, fun i => w586498 (by omega) (hS.2.2 i)⟩,
      ⟨w326738 w552858.1 hu hU' h0 h1, w552858.2⟩, fun j' => ⟨j', rfl⟩,
      Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hu⟩⟩
    by_cases hi : i = u
    · rw [hi]
      simpa using hQb
    · simpa [Function.update_of_ne hi] using w586498 (by omega) (hS.2.1 i)
  ·
    obtain ⟨ℓ, a, ha, hℓ⟩ := w653996 hμ
    have w307834 : ∀ l ∉ S.T,
        pderiv l (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 :=
      fun l hl => by rw [← w744713, w040200 l hl, map_zero]
    have w661051 : aeval t (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F) = 0 := by
      rw [w723645, w845572]
    have w107972 : aeval t (w189505 ℓ
        (aeval (Sum.elim (fun j => C (c j)) X) K : MvPolynomial σ F)) ≠ 0 := by
      rw [hℓ, aeval_C]
      exact ha
    obtain ⟨w336998, j, hj, hT', h0, h1⟩ := w836453 w307834 w661051 w107972
    rw [← w182636] at hT' h0 h1
    have w221876 : w189505 (w336998.map Sum.inr) K ≠ 0 := by
      intro h
      rw [h, map_zero, map_zero, map_zero] at h1
      exact h1 rfl
    refine ⟨⟨S.γ, S.U, S.H, S.T.erase j, Function.update S.R j (w189505 (w336998.map Sum.inr) K)⟩,
      c, ⟨hS.1.trans (by omega), fun i => w586498 (by omega) (hS.2.1 i), fun i => ?_⟩,
      ⟨w552858.1, ?_⟩, fun j' => ⟨j', rfl⟩, Or.inl (Finset.card_erase_lt_of_mem hj)⟩
    · by_cases hi : i = j
      · rw [hi]
        simpa using w586498 (by omega) (w098709 _ w221876)
      · simpa [Function.update_of_ne hi] using w586498 (by omega) (hS.2.2 i)
    · have e : (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
            (Function.update S.R j (w189505 (w336998.map Sum.inr) K) i) : MvPolynomial σ F)) =
          Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
            (aeval (Sum.elim (fun k => C (c k)) X) (w189505 (w336998.map Sum.inr) K)) := by
        funext i
        by_cases hi : i = j
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      change w991101 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c k)) X)
        (Function.update S.R j (w189505 (w336998.map Sum.inr) K) i) : MvPolynomial σ F)) t
      rw [e]
      exact w326738 w552858.2 hj hT' h0 h1

private theorem w140215 {σ F : Type} [Fintype σ] [Field F] [NumberField F]
    (S : v750023 σ) (c : S.γ → F) (t : σ → F) {g b : ℕ}
    (hb : (g + 1) ^ g + g + 1 + (g + 1) * (g + 1) ≤ b) (hσ : Fintype.card σ ≤ g)
    (hS : S.v074912 g) (w552858 : S.w588642 c t) {r : ℝ} (hr : w739731 g r fun i : S.T => t i) :
    ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 b ∧ S'.w588642 c' t ∧
      (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card := by
  classical
  obtain ⟨H, w152520, w403624, w620876, w387121⟩ := hr
  have hT : Fintype.card S.T ≤ g := (Fintype.card_coe S.T ▸ Finset.card_le_univ S.T).trans hσ
  have hcard : H.support.card ≤ (g + 1) ^ g :=
    (w797177 w403624).trans (Nat.pow_le_pow_right (by omega) hT)
  let c' : S.γ ⊕ H.support → F := Sum.elim c fun m => H.coeff m
  let P : MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ := ∑ m : H.support,
    X (Sum.inl (Sum.inr m)) * rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ))
  have hPdeg : P.totalDegree ≤ g + 1 := by
    refine totalDegree_finsetSum_le fun m _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans w403624
  have hPb : v992012 ((g + 1) ^ g + g + 1) P := by
    refine ⟨hPdeg.trans (by omega), (w117407 _ _).trans ?_⟩
    have h1 : ∀ m : H.support, w681076 (X (Sum.inl (Sum.inr m)) *
        rename (Sum.inr ∘ Subtype.val) (monomial (m : S.T →₀ ℕ) (1 : ℤ)) :
          MvPolynomial ((S.γ ⊕ H.support) ⊕ σ) ℤ) = 1 := fun m => by
      rw [rename_monomial, X, monomial_mul_monomial, one_mul, w782054]
    simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]
    exact (hcard.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right two_pos (by omega))
  have hPc : (aeval (Sum.elim (fun k => C (c' k)) X) P : MvPolynomial σ F) =
      rename Subtype.val H := by
    conv_rhs => rw [H.as_sum, map_sum, ← Finset.sum_coe_sort H.support]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, aeval_X, aeval_rename, ← w004164]
    rfl
  have hμ0 : rename Subtype.val H ≠ 0 := fun h =>
    w152520 (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have w661051 : aeval t (rename Subtype.val H) = 0 := by
    rw [aeval_rename]
    exact w387121
  have w307834 : ∀ l ∉ S.T, pderiv l (rename Subtype.val H) = 0 := fun l hl =>
    w981588 (f := (Subtype.val : S.T → σ)) (k := l)
      (fun s h => hl (h ▸ s.2)) H
  obtain ⟨ℓ, a, ha, hℓ⟩ := w653996 hμ0
  have w107972 : aeval t (w189505 ℓ (rename Subtype.val H)) ≠ 0 := by
    rw [hℓ, aeval_C]
    exact ha
  obtain ⟨w336998, j, hj, hT', h0, h1⟩ := w836453 w307834 w661051 w107972
  rw [← hPc, ← w182636] at hT' h0 h1
  have w221876 : w189505 (w336998.map Sum.inr) P ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero, map_zero] at h1
    exact h1 rfl
  have hRb : v992012 b (w189505 (w336998.map Sum.inr) P) := w586498 (by
    have := Nat.mul_le_mul_left (g + 1) ((w284475 w221876).trans hPdeg)
    omega) (w890809 hPb hPdeg _)
  have w428092 : Function.Injective (Sum.map (Sum.inl : S.γ → S.γ ⊕ H.support) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  refine ⟨⟨S.γ ⊕ H.support, S.U.disjSum Finset.univ,
      Sum.elim (fun k => rename Sum.inl (S.H k)) fun _ => 0, S.T.erase j,
      Function.update (fun i => rename (Sum.map Sum.inl id) (S.R i)) j
        (w189505 (w336998.map Sum.inr) P)⟩, c', ⟨?_, ?_, fun i => ?_⟩,
    ⟨w633153 w552858.1 _, ?_⟩, ?_, Finset.card_erase_lt_of_mem hj⟩
  · change Fintype.card (S.γ ⊕ H.support) ≤ b
    rw [Fintype.card_sum, Fintype.card_coe]
    have := hS.1
    omega
  · rintro (k | k)
    · exact (w616258 Sum.inl_injective).2 (w586498 (by omega) (hS.2.1 k))
    · exact w231464 b
  · by_cases hi : i = j
    · rw [hi]
      simpa using hRb
    · simpa [Function.update_of_ne hi] using
        (w616258 w428092).2 (w586498 (by omega) (hS.2.2 i))
  · have e : (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
          (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (w189505 (w336998.map Sum.inr) P) i) :
            MvPolynomial σ F)) =
        Function.update (fun i => aeval (Sum.elim (fun k => C (c k)) X) (S.R i)) j
          (aeval (Sum.elim (fun k => C (c' k)) X) (w189505 (w336998.map Sum.inr) P)) := by
      funext i
      by_cases hi : i = j
      · rw [hi, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, aeval_rename, Sum.elim_comp_map]
        rfl
    change w991101 (S.T.erase j) (fun i => (aeval (Sum.elim (fun k => C (c' k)) X) (Function.update
      (fun i => rename (Sum.map Sum.inl id) (S.R i)) j (w189505 (w336998.map Sum.inr) P) i) :
        MvPolynomial σ F)) t
    rw [e]
    exact w326738 w552858.2 hj hT' h0 h1
  · rintro (k | m)
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr (w620876 m)

theorem w310451 : w789465 := by
  intro G G' hG g σ F _ _ _ S c t hσ hS w552858
  have hb := w118372 hG g
  have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (g + 1) ^ g ≤ (g + 2) ^ (g + 2) :=
    (Nat.pow_le_pow_left (by omega) g).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨fun hE => w269752 S c t (by nlinarith) hS w552858 hE,
    fun r hr => w140215 S c t (by nlinarith) hσ hS w552858 hr⟩

end w439130.V.w618655
