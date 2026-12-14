module
public import P.M19932
public import P.M11430

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem w716302 {K F' : Type} [Field K] [Field F'] (z : v294081 K F') :
    z.val 0 = 0 := by
  simp only [v294081.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

theorem w341997 (hG : w767388 G) (w778637 : v518328.w249398 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : w369756 P m k u f) (w240261 : v686540 P T g₁ m k u f) {F : Type} [Field F] [NumberField F]
    (z : v294081 P.K F) (hz : w845992 (G g₁) (P.x ∘ T) z) (w : FinitePlace F)
    (hN : ∀ N' : ℕ, 0 < N' → N' ≤ G g₁ → w (N' : F) = 1)
    (hD : ¬ w874488.w621167 P (fun b => z.val (P.x b)) w) :
    ∃ I : Fin P.n → Fin t, P.w965591 (u ∘ I) ≠ 0 ∧ ∀ l, w (z.val (u (I l))) = 1 := by
  classical
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => w (z.val (P.x b))
  obtain ⟨j, hj0, hj1⟩ := w997207 hG w240261 z hz w hD b hb
  by_contra hcon
  set U : Set (Fin t) := {l | w (z.val (u l)) = 1} with w119769
  have hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.w965591 (u ∘ I) = 0 := by
    intro I hI
    by_contra w513829
    exact hcon ⟨I, w513829, hI⟩
  have hUc : Fintype.card U ≤ t := by
    exact (Fintype.card_le_of_injective (Subtype.val : U → Fin t) Subtype.val_injective).trans
      (Fintype.card_fin t).le
  have hcard := w240261.card
  let a : Fin (P.M + 1) ⊕ Unit ⊕ U ⊕ U → P.K :=
    Sum.elim (fun i => P.x i / P.x b)
      (Sum.elim (fun _ => (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹)
        (Sum.elim (fun l => u l) fun l => (u l)⁻¹))
  let c : ↥Uᶜ → P.K := fun l => if w (z.val (u l)) < 1 then u l else (u l)⁻¹
  have hFa : (w198646 P T hind).w889322 g₁ a := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
      omega
    · rintro (i | _ | l | l)
      · exact w240261.ratio i b
      · exact (w240261.form j b).2
      · exact (w240261.unit l).1
      · exact (w240261.unit l).2
  have hFc : (w198646 P T hind).w889322 g₁ c := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin P.n) ≤ g₁
      simp only [Fintype.card_fin]
      omega
    · have : Fintype.card ↥Uᶜ ≤ t := by
        exact (Fintype.card_le_of_injective (Subtype.val : ↥Uᶜ → Fin t) Subtype.val_injective).trans
          (Fintype.card_fin t).le
      omega
    · intro l
      change w854558 g₁ (P.x ∘ T) (if w (z.val (u l)) < 1 then u l else (u l)⁻¹)
      split_ifs
      · exact (w240261.unit l).1
      · exact (w240261.unit l).2
  have w107972 : ∀ O : ValuationSubring (AlgebraicClosure P.K),
      (∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O) → (∀ i, algebraMap P.K _ (a i) ∈ O) →
      ∃ k, 1 ≤ O.valuation (algebraMap P.K _ (c k)) := by
    intro O hQ ha
    let w848696 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have hmem : ∀ d : P.K, d ∈ w848696 ↔ algebraMap P.K _ d ∈ O := fun d => ValuationSubring.mem_comap
    have w686030 : ∀ q : ℚ, (q : P.K) ∈ w848696 := fun q => by
      rw [hmem, map_ratCast]
      exact hQ q
    have hb₀ : ∀ i, P.x i / P.x b ∈ w848696 := fun i => (hmem _).2 (ha (Sum.inl i))
    have w095346 : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ w848696 :=
      (hmem _).2 (ha (Sum.inr (Sum.inl ())))
    obtain ⟨l, w898940, w308160, w239942, w667311⟩ := w815830 hF w848696 w686030 b hb₀ j hj0 w095346 U hU
    have key : ∀ d : P.K, d ≠ 0 → d ∈ w848696 → d⁻¹ ∈ w848696 → 1 ≤ O.valuation (algebraMap P.K _ d) := by
      intro d hd h1 h2
      rw [w978000 O ((map_ne_zero _).2 hd) ((hmem _).1 h1)
        (by rw [← map_inv₀ (algebraMap P.K _)]; exact (hmem _).1 h2)]
    refine ⟨⟨l, w898940⟩, ?_⟩
    change 1 ≤ O.valuation (algebraMap P.K _ (if w (z.val (u l)) < 1 then u l else (u l)⁻¹))
    split_ifs
    · exact key _ w308160 w239942 w667311
    · exact key _ (inv_ne_zero w308160) w667311 (by rwa [inv_inv])
  have ha : ∀ i, w.1 (z.val (a i)) ≤ 1 := by
    rintro (i | _ | l | l)
    · change w (z.val (P.x i / P.x b)) ≤ 1
      by_cases hxb : P.x b = 0
      · simp [hxb, w716302]
      · obtain ⟨hinv, -⟩ := w121472 z hG hz (w240261.coord b).1 (w240261.coord b).2 hxb
        rw [div_eq_mul_inv, w215260 z hG hz (w240261.coord i).1 (w240261.coord b).2, hinv,
          map_mul, map_inv₀, ← div_eq_mul_inv]
        exact div_le_one_of_le₀ (hb i) (apply_nonneg w _)
    · exact hj1
    · exact (show w (z.val (u l)) = 1 from l.2).le
    · have w308160 : u l ≠ 0 := by
        intro h
        have h1 : w (z.val (u l)) = 1 := l.2
        rw [h, w716302, map_zero] at h1
        exact zero_ne_one h1
      change w (z.val (u l)⁻¹) ≤ 1
      rw [(w121472 z hG hz (w240261.unit l).1 (w240261.unit l).2 w308160).1, map_inv₀,
        show w (z.val (u l)) = 1 from l.2, inv_one]
  obtain ⟨N₀, hN₀, w598897, k, hk⟩ := w778637 (w198646 P T hind) g₁ _ _ a c hFa hFc w107972 F z w.1 hz ha
  rw [w754632, one_mul] at hk
  have h1 : 1 ≤ w (z.val (if w (z.val (u k)) < 1 then u k else (u k)⁻¹)) := by
    have hN1 : w.1 (N₀ : F) = 1 := hN N₀ w598897 hN₀
    rw [hN1] at hk
    exact hk
  have w578897 : w (z.val (u k)) ≠ 1 := k.2
  split_ifs at h1 with hlt
  · linarith
  · have hgt : 1 < w (z.val (u k)) := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm w578897)
    have w532320 : u k ≠ 0 := by
      intro h
      rw [h, w716302, map_zero] at hgt
      linarith
    rw [(w121472 z hG hz (w240261.unit k).1 (w240261.unit k).2 w532320).1, map_inv₀] at h1
    exact absurd h1 (not_le.2 (inv_lt_one_of_one_lt₀ hgt))

end w439130.w056610.w142954
