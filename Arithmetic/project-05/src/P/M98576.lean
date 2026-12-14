import P.M68327
import P.M55100

noncomputable section
namespace w439130.v861911
open w313156 w351061 NumberField Height MvPolynomial Module V V.v878938

open Classical in
private theorem w850255 {S T : System} (w105730 : S.σ ≃ T.σ) (w475920 : S.ν ≃ T.ν)
    (eB : Set.range S.β ≃ T.B) (hβ : ∀ l, T.β (Equiv.sumCongr w105730 w475920 l) = eB ⟨S.β l, Set.mem_range_self l⟩)
    (hρ : ∀ i, T.ρ (w475920 i) = rename (Equiv.sumCongr w105730 w475920) (S.ρ i)) {Λ : Set (S.σ ⊕ S.ν)}
    {Λ' : Set (T.σ ⊕ T.ν)} (hΛ : ∀ l, Equiv.sumCongr w105730 w475920 l ∈ Λ' ↔ l ∈ Λ) {𝒟 : Set ℕ} {a b : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) {e : ℕ} {C : ℕ → ℝ}
    (hT : ∀ (F : Type) [Field F] [NumberField F] (x : T.σ ⊕ T.ν → F) (v : T.σ → T.σ ⊕ T.ν → F),
      finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ', x l ≠ 0) → T.v724991 x v → T.w536890 e x ∨
        w495671 T Λ' x v ≤ ∑ s, w485692 T.β x (T.β (.inl s)) + ε * ∑ k, w485692 T.β x k +
          w743146 T.β Λ' x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|))
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (hd : finrank ℚ F ∈ 𝒟) (hx : ∀ l ∈ Λ, x l ≠ 0) (hyp : S.v724991 x v) : S.w536890 e x ∨
      w495671 S Λ x v ≤ ∑ s, w485692 S.β x (S.β (.inl s)) + ε * ∑ k, w485692 S.β x k +
        w743146 S.β Λ x + a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|) := by
  set E := Equiv.sumCongr w105730 w475920 with hE
  have w076789 : ∀ s, E (.inl s) = .inl (w105730 s) := fun _ => rfl
  have w433009 : ∀ t, E.symm (.inl t) = .inl (w105730.symm t) := fun _ => rfl
  have w992998 : ∀ j, E.symm (.inr j) = .inr (w475920.symm j) := fun _ => rfl
  have w694965 : ∀ i, T.ρ i = rename E (S.ρ (w475920.symm i)) := fun i => by
    rw [← hρ, Equiv.apply_symm_apply]
  have hβ' : ∀ l, T.β l = eB ⟨S.β (E.symm l), Set.mem_range_self _⟩ := fun l => by
    rw [← hβ, Equiv.apply_symm_apply]
  have w784928 : ∀ s, T.β (.inl (w105730 s)) = eB ⟨S.β (.inl s), Set.mem_range_self _⟩ := fun s => by
    rw [← w076789, hβ]
  have w294159 : ∀ t, T.β (.inl t) = eB ⟨S.β (.inl (w105730.symm t)), Set.mem_range_self _⟩ := fun t => by
    rw [← w784928, Equiv.apply_symm_apply]
  obtain ⟨h0, w557112, w637352, htan⟩ := hyp
  obtain ⟨x', hx'⟩ : ∃ x' : T.σ ⊕ T.ν → F, x' = x ∘ E.symm := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : T.σ → T.σ ⊕ T.ν → F, ∀ s l, v' s l = v (w105730.symm s) (E.symm l) :=
    ⟨_, fun _ _ => rfl⟩
  have hxE : x' ∘ E = x := by
    rw [hx']
    funext l
    simp
  have hpd : ∀ i l, aeval x' (pderiv l (T.ρ i)) = aeval x (pderiv (E.symm l) (S.ρ (w475920.symm i))) := by
    intro i l
    obtain ⟨l, rfl⟩ := E.surjective l
    rw [w694965 i, pderiv_rename E.injective, aeval_rename, hxE, E.symm_apply_apply]
  have w254762 : T.v724991 x' v' := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w694965 i, aeval_rename, hxE]
      exact h0 _
    · have hm : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (T.ρ i))) =
          (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).submatrix w475920.symm w475920.symm := by
        ext i j
        simp [hpd, w992998]
      rw [hm, Matrix.det_submatrix_equiv_self]
      exact w557112
    · rw [hv', w433009, w637352]
      simp
    · calc ∑ l, v' s l * aeval x' (pderiv l (T.ρ i))
          = ∑ l, v (w105730.symm s) (E.symm l) * aeval x (pderiv (E.symm l) (S.ρ (w475920.symm i))) := by
            simp only [hv', hpd]
        _ = ∑ l, v (w105730.symm s) l * aeval x (pderiv l (S.ρ (w475920.symm i))) :=
            Equiv.sum_comp E.symm (fun l => v (w105730.symm s) l * aeval x (pderiv l (S.ρ (w475920.symm i))))
        _ = 0 := htan _ _
  have w954643 : ∀ l ∈ Λ', x' l ≠ 0 := by
    intro l hl
    rw [hx', Function.comp_apply]
    exact hx _ ((hΛ _).mp (by rwa [Equiv.apply_symm_apply]))
  rcases hT F x' v' hd w954643 w254762 with ⟨H, w713276, hs, hz⟩ | hle
  · left
    have hL : ∀ t, w388948 S.β eB (Pi.single (T.β (.inl t)) 1) =
        Pi.single (S.β (.inl (w105730.symm t))) 1 := by
      intro t
      funext b
      rw [w278793, w294159]
      by_cases hb : b ∈ Set.range S.β
      · simp only [hb, ↓reduceDIte, Pi.single_apply, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      · have w713276 : b ≠ S.β (.inl (w105730.symm t)) := fun h => hb (h ▸ Set.mem_range_self _)
        simp only [hb, ↓reduceDIte, Pi.single_apply, w713276, ↓reduceIte]
    refine ⟨rename w105730.symm H, fun h => w713276 (rename_injective _ w105730.symm.injective (by rw [h, map_zero])),
      w723486 w105730.symm (w388948 S.β eB) hL hs, ?_⟩
    have hc : (x ∘ Sum.inl) ∘ w105730.symm = x' ∘ Sum.inl := by
      funext t
      simp [hx', w433009]
    rw [aeval_rename, hc]
    exact hz
  · right
    have hJ1 : ∀ I : S.σ → S.σ ⊕ S.ν, S.β ∘ I = S.β ∘ Sum.inl → T.β ∘ (E ∘ I ∘ w105730.symm) = T.β ∘ Sum.inl := by
      intro I hI
      funext t
      have h1 := congrFun hI (w105730.symm t)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ, w294159]
      exact congrArg eB (Subtype.ext h1)
    have hJ2 : ∀ I : T.σ → T.σ ⊕ T.ν, T.β ∘ I = T.β ∘ Sum.inl → S.β ∘ (E.symm ∘ I ∘ w105730) = S.β ∘ Sum.inl := by
      intro I hI
      funext s
      have h1 := congrFun hI (w105730 s)
      simp only [Function.comp_apply] at h1 ⊢
      rw [hβ' (I (w105730 s)), w784928] at h1
      have h2 := congrArg Subtype.val (eB.injective h1)
      simpa using h2
    let J : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} ≃
        {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) // T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} :=
      { toFun := fun p => ⟨(E ∘ p.1.1 ∘ w105730.symm, E ∘ p.1.2 ∘ w105730.symm), hJ1 _ p.2.1, hJ1 _ p.2.2⟩
        invFun := fun p => ⟨(E.symm ∘ p.1.1 ∘ w105730, E.symm ∘ p.1.2 ∘ w105730), hJ2 _ p.2.1, hJ2 _ p.2.2⟩
        left_inv := fun p => Subtype.ext (Prod.ext (funext fun s => by simp) (funext fun s => by simp))
        right_inv := fun p => Subtype.ext (Prod.ext (funext fun t => by simp) (funext fun t => by simp)) }
    have w346771 : (fun p : {p : (T.σ → T.σ ⊕ T.ν) × (T.σ → T.σ ⊕ T.ν) //
        T.β ∘ p.1 = T.β ∘ .inl ∧ T.β ∘ p.2 = T.β ∘ .inl} => w544777 Λ' x' v' p.1.1 p.1.2) ∘ J =
        fun p => w544777 Λ x v p.1.1 p.1.2 := by
      funext p
      simp only [Function.comp_apply, J, Equiv.coe_fn_mk]
      unfold w544777
      congr 1
      · rw [← Matrix.det_submatrix_equiv_self w105730.symm (Matrix.of fun s t => v s (p.1.1 t))]
        congr 1
        ext s t
        simp [hv']
      · refine (Finset.prod_congr rfl fun t _ => ?_).trans (Equiv.prod_comp w105730.symm
          fun s => if p.1.1 s ∈ Λ then x (p.1.2 s) / x (p.1.1 s) else 1)
        simp only [Function.comp_apply, hΛ, hx', Equiv.symm_apply_apply]
    have w371883 : w495671 S Λ x v = w495671 T Λ' x' v' := by
      unfold w495671
      rw [← w346771, logHeight_comp_equiv]
    have w937357 : w743146 T.β Λ' x' = w743146 S.β Λ x := by
      unfold w743146
      refine finsum_congr fun w => ?_
      congr 1
      refine propext ⟨?_, ?_⟩
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E.symm l, (hΛ _).mp (by rwa [Equiv.apply_symm_apply]), E.symm l', ?_, by simpa [hx'] using hw⟩
        rw [hβ' l', hβ' l] at hb
        simpa using congrArg Subtype.val (eB.injective hb)
      · rintro ⟨l, hl, l', hb, hw⟩
        refine ⟨E l, (hΛ l).mpr hl, E l', ?_, by simpa [hx'] using hw⟩
        rw [hβ, hβ]
        simp only [hb]
    have w150941 : ∀ b (hb : b ∈ Set.range S.β), w485692 T.β x' (eB ⟨b, hb⟩) = w485692 S.β x b := by
      intro b hb
      unfold w313156.w485692
      let K : {l // S.β l = b} ≃ {l // T.β l = eB ⟨b, hb⟩} :=
        E.subtypeEquiv fun l => by rw [hβ, eB.apply_eq_iff_eq, Subtype.mk.injEq]
      rw [← logHeight_comp_equiv K]
      congr 1
      funext l
      simp [K, hx']
    have w703883 : ∑ t, w485692 T.β x' (T.β (.inl t)) = ∑ s, w485692 S.β x (S.β (.inl s)) := by
      rw [← Equiv.sum_comp w105730]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [w784928, w150941]
    have w182475 : ∑ b, w485692 T.β x' b ≤ ∑ b, w485692 S.β x b := by
      rw [← Equiv.sum_comp eB]
      calc ∑ r : Set.range S.β, w485692 T.β x' (eB r)
          = ∑ r : Set.range S.β, w485692 S.β x r.1 := Finset.sum_congr rfl fun r _ => w150941 r.1 r.2
        _ = ∑ b ∈ Finset.univ.map (Function.Embedding.subtype _), w485692 S.β x b :=
            (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ Set.range S.β))
              (w485692 S.β x)).symm
        _ ≤ ∑ b, w485692 S.β x b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => logHeight_nonneg _
    rw [w371883, ← w937357]
    refine hle.trans ?_
    rw [w703883]
    have h3 := mul_le_mul_of_nonneg_left w182475 hε
    linarith

theorem w393796 : w155855 := by
  classical
  intro 𝒟 a b h
  have key : ∀ (n r c m : ℕ) (p : (Fin r ⊕ Fin c → Fin m) × (Fin c → MvPolynomial (Fin r ⊕ Fin c) ℤ))
      (hp : p ∈ w535561 n r c m) (Λ : Finset (Fin r ⊕ Fin c)),
      w500735 (System.w134502 p hp) (Λ : Set (Fin r ⊕ Fin c)) 𝒟 a b (1 / ((n : ℝ) + 1)) fun _ _ _ => True :=
    fun n r c m p hp Λ => h _ _ _ (by positivity)
  unfold w500735 at key
  choose E Cb w355375 using key
  obtain ⟨w779527, w758808⟩ : ∃ w779527 : ℕ → ℕ, ∀ n r c m p hp Λ, r ≤ n → c ≤ n → m ≤ n → E n r c m p hp Λ ≤ w779527 n := by
    refine ⟨fun n => ∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (w641592 n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        E n r c m q.1 ((w641592 n r c m).mem_toFinset.mp q.2) Λ, fun n r c m p hp Λ hr hc hm => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (w641592 n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), E n r c m q.1 ((w641592 n r c m).mem_toFinset.mp q.2) Λ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨p, (w641592 n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => E n r c m p hp Λ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ Λ)
  obtain ⟨w915899, w177481⟩ : ∃ w915899 : ℕ → ℕ → ℕ, ∀ n r c m p hp Λ d, r ≤ n → c ≤ n → m ≤ n →
      Cb n r c m p hp Λ d ≤ (w915899 n d : ℝ) := by
    refine ⟨fun n d => ⌈∑ r ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
      ∑ q ∈ (w641592 n r c m).toFinset.attach, ∑ Λ : Finset (Fin r ⊕ Fin c),
        |Cb n r c m q.1 ((w641592 n r c m).mem_toFinset.mp q.2) Λ d|⌉₊,
      fun n r c m p hp Λ d hr hc hm => ?_⟩
    refine (le_abs_self _).trans (le_trans ?_ (Nat.le_ceil _))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hc)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun q : (w641592 n r c m).toFinset =>
      ∑ Λ : Finset (Fin r ⊕ Fin c), |Cb n r c m q.1 ((w641592 n r c m).mem_toFinset.mp q.2) Λ d|)
      (fun _ _ => by positivity) (Finset.mem_attach _ ⟨p, (w641592 n r c m).mem_toFinset.mpr hp⟩))
    exact Finset.single_le_sum (f := fun Λ => |Cb n r c m p hp Λ d|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ Λ)
  refine ⟨w779527, w915899, ?_⟩
  intro n σ ν L _ _ _ _ _ _ β ρ Λ _ hcard w740289 F _ _ x v hd hx h0 w557112 w637352 htan
  let S : System :=
    { σ := σ, ν := ν, B := L, β := β, ρ := ρ
      homogeneous := fun i => by
        have hs := w740289 i
        unfold w313156.v721114 at hs
        exact hs.1 }
  obtain ⟨w105730⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨w475920⟩ : Nonempty (ν ≃ Fin (Fintype.card ν)) := ⟨Fintype.equivFin ν⟩
  obtain ⟨eB⟩ : Nonempty (Set.range β ≃ Fin (Fintype.card (Set.range β))) := ⟨Fintype.equivFin _⟩
  have hcards : Fintype.card σ + Fintype.card ν ≤ n := by
    rw [← Fintype.card_sum]
    exact hcard
  have hm : Fintype.card (Set.range β) ≤ n := (Fintype.card_range_le β).trans hcard
  obtain ⟨β', hβ'⟩ : ∃ β' : Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν) → Fin (Fintype.card (Set.range β)),
      ∀ l, β' l = eB ⟨β ((Equiv.sumCongr w105730 w475920).symm l), Set.mem_range_self _⟩ := ⟨_, fun _ => rfl⟩
  obtain ⟨ρ', w694965⟩ : ∃ ρ' : Fin (Fintype.card ν) → MvPolynomial (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) ℤ,
      ∀ i, ρ' i = rename (Equiv.sumCongr w105730 w475920) (ρ (w475920.symm i)) := ⟨_, fun _ => rfl⟩
  have hp : (β', ρ') ∈ w535561 n _ _ _ := by
    rw [w535561, Set.mem_ofPred_eq]
    intro i
    show w313156.v721114 β' n (ρ' i)
    rw [w694965 i]
    refine w723486 _ (w781638 (Set.range β) eB) (fun l => ?_) (w740289 (w475920.symm i))
    have hb : β' (Equiv.sumCongr w105730 w475920 l) = eB ⟨β l, Set.mem_range_self l⟩ := by
      rw [hβ', Equiv.symm_apply_apply]
    rw [hb]
    funext j
    rw [w776297, Pi.single_apply, Pi.single_apply]
    by_cases hj : j = eB ⟨β l, Set.mem_range_self l⟩
    · subst hj
      simp
    · have hj' : (eB.symm j).1 ≠ β l := fun h1 => hj ((Equiv.symm_apply_eq eB).mp (Subtype.ext h1))
      simp only [hj, hj', ↓reduceIte]
  let w378617 : Finset (Fin (Fintype.card σ) ⊕ Fin (Fintype.card ν)) :=
    Finset.univ.filter fun l => (Equiv.sumCongr w105730 w475920).symm l ∈ Λ
  have hΛ : ∀ l, Equiv.sumCongr w105730 w475920 l ∈ (w378617 : Set _) ↔ l ∈ Λ := fun l => by
    simp only [w378617, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  have hS := w850255 (S := S) (T := System.w134502 (β', ρ') hp) w105730 w475920 eB
    (fun l => (hβ' (Equiv.sumCongr w105730 w475920 l)).trans
      (congrArg eB (Subtype.ext (congrArg β (Equiv.symm_apply_apply _ l)))))
    (fun i => (w694965 (w475920 i)).trans (congrArg (rename _) (congrArg ρ (Equiv.symm_apply_apply w475920 i))))
    hΛ (by positivity) (fun F _ _ x v hd hx hyp => (w355375 n _ _ _ (β', ρ') hp w378617 F x v hd hx hyp trivial))
    F x v hd hx ⟨h0, w557112, w637352, htan⟩
  rcases hS with ⟨H, w713276, hs, hz⟩ | hle
  · exact Or.inl ⟨H, w713276, w920146 (w758808 n _ _ _ _ hp w378617 (by omega) (by omega) hm) hs, hz⟩
  · refine Or.inr (hle.trans ?_)
    have hC := w177481 n _ _ _ _ hp w378617 (finrank ℚ F) (by omega) (by omega) hm
    have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have h1 := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast h1
    have hL := Real.log_nonneg hD
    have w918091 : 0 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by positivity
    have h3 := mul_le_mul_of_nonneg_right hC w918091
    push_cast
    dsimp only [S]
    linarith

end w439130.v861911
