import P.M91932

noncomputable section
namespace w439130.v861911.w071360
open V.v878938 Finset

variable {S : System} {Λ : Set (S.σ ⊕ S.ν)} {F : Type} [Field F] {abv : AbsoluteValue F ℝ}
  {x : S.σ ⊕ S.ν → F} {b : S.B → S.σ ⊕ S.ν}

private theorem w523016 (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s)) (s : S.σ) :
    v668546 S Λ abv x b (b (S.β (.inl s))) = abv (x (b (S.β (.inl s)))) := by
  unfold v668546
  split_ifs
  · rfl
  · rw [hb s]

private theorem w312771 (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : abv (x l) ≤ v668546 S Λ abv x b l := by
  unfold v668546
  split_ifs
  · exact le_rfl
  · rw [hl]
    exact hmax t l hl

private theorem v195959 (hΛ : ∀ l ∈ Λ, x l ≠ 0) (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0)
    {t : S.σ} {l : S.σ ⊕ S.ν} (hl : S.β l = S.β (.inl t)) : 0 < v668546 S Λ abv x b l := by
  unfold v668546
  split_ifs with h
  · exact abv.pos (hΛ l h)
  · rw [hl]
    exact abv.pos (hxb t)

private theorem w504467 (J : S.σ → S.σ ⊕ S.ν) (t : S.σ) (c : S.σ ⊕ S.ν) :
    (∏ r, v668546 S Λ abv x b (J r)) * v668546 S Λ abv x b c =
      (∏ r, v668546 S Λ abv x b (Function.update J t c r)) * v668546 S Λ abv x b (J t) := by
  rw [← Finset.mul_prod_erase univ (fun r => v668546 S Λ abv x b (J r)) (mem_univ t),
    ← Finset.mul_prod_erase univ (fun r => v668546 S Λ abv x b (Function.update J t c r)) (mem_univ t)]
  have w220781 : ∏ r ∈ univ.erase t, v668546 S Λ abv x b (Function.update J t c r) =
      ∏ r ∈ univ.erase t, v668546 S Λ abv x b (J r) :=
    Finset.prod_congr rfl fun r hr => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  simp only [Function.update_self, w220781]
  ring

theorem w223256 : w014273 := by
  intro hex S Λ F _ x v h hΛ lead abv κ w169478 hκ b hb hmax hxb
  classical
  set W : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => ∏ t, v668546 S Λ abv x b (J t) with hW
  set Q : (S.σ → S.σ ⊕ S.ν) → ℝ := fun J => abv (w094451.v015178 S v J) / W J with hQ
  have w546108 : ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) → 0 < W J :=
    fun J w513829 => Finset.prod_pos fun t _ => v195959 hΛ hxb (w513829 t)
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with w926297
  have w713276 : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, w859584, w651298⟩ := Finset.exists_max_image good Q w713276
  have w913273 := w859584
  simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and] at w913273
  refine ⟨I, w913273.1, w913273.2, ?_⟩
  set w757149 : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with w373821
  have w307765 : 0 ≤ Q I := div_nonneg (abv.nonneg _) (w546108 I w913273.1).le
  have w531677 : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → w757149 J = ∅ → Q J ≤ Q I := by
    intro J w513829 w531709
    apply w651298
    simp only [w926297, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨w513829, fun s hs => ?_⟩
    by_contra w713276
    have hmem : s ∈ w757149 J := by simp [w373821, hs, w713276]
    rw [w531709] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (w757149 J).card ≤ n → Q J ≤ κ ^ n * Q I := by
    intro n
    induction n with
    | zero =>
      intro J w513829 hc
      simpa using w531677 J w513829 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J w513829 hc
      by_cases w531709 : w757149 J = ∅
      · calc Q J ≤ Q I := w531677 J w513829 w531709
          _ ≤ κ ^ (n + 1) * Q I := le_mul_of_one_le_left w307765 (one_le_pow₀ w169478)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr w531709
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [w373821] using hs
      obtain ⟨t, ht, hle⟩ := hex S F x v h abv κ hκ J w513829 s (b (S.β (.inl s))) (hb s)
      set U : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) with hU
      set J' : S.σ → S.σ ⊕ S.ν := U ∘ Equiv.swap s t with hJ'
      have w721042 : ∀ r, S.β (U r) = S.β (.inl r) := by
        intro r
        by_cases w098450 : r = t
        · rw [w098450, hU, Function.update_self, hb s, ht]
        · rw [hU, Function.update_of_ne w098450, w513829 r]
      have w577735 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, hU, Function.update_self, hb s]
        by_cases w098450 : r = t
        · have hst : s ≠ t := fun hh => hrs (w098450.trans hh.symm)
          rw [w098450, Equiv.swap_apply_right, hU, Function.update_of_ne hst, w513829 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs w098450, hU, Function.update_of_ne w098450, w513829 r]
      have hsub : w757149 J' ⊆ (w757149 J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [w373821] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, hU, Function.update_self]
        have w098450 : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have w495434 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs w098450, hU, Function.update_of_ne w098450]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [w373821, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, w495434 ▸ hr'.2⟩
      have hc' : (w757149 J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have w255835 : Q J' = Q U := by
        simp only [hQ, hW, hJ', w094451.w081159 S]
        congr 1
        exact Equiv.prod_comp (Equiv.swap s t) fun r => v668546 S Λ abv x b (U r)
      have hwb : 0 < v668546 S Λ abv x b (b (S.β (.inl s))) := by
        rw [w523016 hb s]
        exact abv.pos (hxb s)
      have hWU := w546108 U w721042
      have w550566 := w546108 J w513829
      have w986404 : Q J ≤ κ * Q U := by
        have w728137 := w504467 (Λ := Λ) (abv := abv) (x := x) (b := b) J t (b (S.β (.inl s)))
        have hJt := w312771 (Λ := Λ) hmax (w513829 t)
        rw [w523016 hb s] at w728137 hwb
        rw [hQ]
        simp only
        rw [div_le_iff₀ w550566]
        apply le_of_mul_le_mul_right _ hwb
        calc abv (w094451.v015178 S v J) * abv (x (b (S.β (.inl s))))
            = abv (x (b (S.β (.inl s)))) * abv (w094451.v015178 S v J) := by ring
          _ ≤ κ * abv (x (J t)) * abv (w094451.v015178 S v U) := hle
          _ ≤ κ * v668546 S Λ abv x b (J t) * abv (w094451.v015178 S v U) := by
            gcongr
          _ = κ * (abv (w094451.v015178 S v U) / W U) * (W U * v668546 S Λ abv x b (J t)) := by
            field_simp
          _ = κ * (abv (w094451.v015178 S v U) / W U) * W J * abv (x (b (S.β (.inl s)))) := by
            have w689457 : W J * abv (x (b (S.β (.inl s)))) = W U * v668546 S Λ abv x b (J t) := w728137
            rw [mul_assoc _ (W J), w689457]
      calc Q J ≤ κ * Q U := w986404
        _ = κ * Q J' := by rw [w255835]
        _ ≤ κ * (κ ^ n * Q I) := mul_le_mul_of_nonneg_left (ih J' w577735 hc') (by linarith)
        _ = κ ^ (n + 1) * Q I := by ring
  intro J w513829
  have w686241 := step _ J w513829 (Finset.card_le_univ _)
  have w550566 := w546108 J w513829
  have w694585 := w546108 I w913273.1
  change abv (w094451.v015178 S v J) * W I ≤
    κ ^ Fintype.card S.σ * abv (w094451.v015178 S v I) * W J
  simp only [hQ] at w686241
  rw [div_le_iff₀ w550566] at w686241
  calc abv (w094451.v015178 S v J) * W I
      ≤ κ ^ Fintype.card S.σ * (abv (w094451.v015178 S v I) / W I) * W J * W I :=
        mul_le_mul_of_nonneg_right w686241 w694585.le
    _ = κ ^ Fintype.card S.σ * abv (w094451.v015178 S v I) * W J := by
      field_simp

end w439130.v861911.w071360
