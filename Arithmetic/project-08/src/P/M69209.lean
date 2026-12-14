module
public import P.M09629
import P.M69170
import P.M36901
import P.M11086
import P.M93200

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

private theorem w371357 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : v566686 F K) {f : K} (hf : f ∈ O.1) :
    O.1.valuation (f - algebraMap F K (v080867 O f)) < 1 := by
  have e : v080867 O f = (O.2.2 f hf).choose := by simp [v080867, hf]
  rw [e]
  exact (O.2.2 f hf).choose_spec

private theorem w727970 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : v566686 F K) {f : K} {c : F} (hf : f ∈ O.1) (h : O.1.valuation (f - algebraMap F K c) < 1) :
    v080867 O f = c := by
  by_contra w713276
  have e : algebraMap F K (v080867 O f - c) =
      (f - algebraMap F K c) - (f - algebraMap F K (v080867 O f)) := by rw [map_sub]; ring
  have hlt : O.1.valuation (algebraMap F K (v080867 O f - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (w371357 O hf))
  rw [w439130.w843312.w600824.w667350 O.2.1 (sub_ne_zero.2 w713276)]
    at hlt
  exact lt_irrefl _ hlt

private theorem w190842 {F K : Type} [Field F] [Field K] [Algebra F K]
    (O : v566686 F K) {f : K} (hf : f ∉ O.1) : v080867 O f = 0 := by
  simp [v080867, hf]

private theorem w637527 {k F : Type} [Field k] [Field F] (z : v294081 k F) (ι : k →+* F)
    (hz : ∀ c, z.val c = ι c) (G : k[X][X]) : spec z G = G.map (mapRingHom ι) := by
  have h1 : ∀ B : k[X], w972464 z B = B.map ι := fun B => by
    ext n
    rw [w972464, finsetSum_coeff, coeff_map]
    simp only [coeff_monomial, hz]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · rw [notMem_support_iff.mp hn, map_zero]
  ext1 n
  rw [spec, finsetSum_coeff, coeff_map]
  simp only [coeff_monomial, h1]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · rw [notMem_support_iff.mp hn, coe_mapRingHom, Polynomial.map_zero]

private theorem w908050 {α β : Type} (f : α → β) (T : Finset β) {m : ℕ∞}
    (hm : ∀ b, (f ⁻¹' {b}).encard ≤ m) : (f ⁻¹' (T : Set β)).encard ≤ (T.card : ℕ∞) * m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert b T hb ih =>
    rw [Finset.coe_insert, Set.insert_eq, Set.preimage_union, Finset.card_insert_of_notMem hb]
    calc (f ⁻¹' {b} ∪ f ⁻¹' (T : Set β)).encard ≤ (f ⁻¹' {b}).encard + (f ⁻¹' (T : Set β)).encard :=
          Set.encard_union_le _ _
      _ ≤ m + (T.card : ℕ∞) * m := add_le_add (hm b) ih
      _ = ((T.card + 1 : ℕ) : ℕ∞) * m := by push_cast; ring

private theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (k x : ℕ) : x ≤ G^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hx : x ≤ G x :=
      le_trans (le_trans (by omega : x ≤ x + 2) (Nat.le_self_pow (by omega) _)) (hG.2 x)
    exact le_trans hx (ih _)

private theorem v708517 (g : ℕ) : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ (g + 2) ^ (g + 2) := by
  rcases lt_or_ge g 3 with h | h
  · interval_cases g <;> norm_num
  · calc 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ 2 * g * (1 + g + g ^ 2 * (2 * g)) := by
          gcongr; omega
      _ ≤ (g + 2) ^ 5 := by ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 5)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w897291 {k K : Type} [Field k] [DecidableEq k] [Field K] [Algebra k K]
    {P : k[X][X]} {t y : K}
    (hM : w887255 P t y) : w887255 P.primPart t y := by
  have hP0 : P ≠ 0 := fun h => by simpa [h] using hM.natDegree_pos
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  have w795580 : P.primPart.natDegree = P.natDegree := natDegree_primPart P
  refine ⟨hM.transcendental, hM.adjoin_eq, ?_, w795580 ▸ hM.natDegree_pos, w795580 ▸ hM.natDegree_eq⟩
  have w432456 := hM.root
  rw [eq_C_content_mul_primPart P, eval₂_mul, eval₂_C] at w432456
  refine (mul_eq_zero.1 w432456).resolve_left fun h => hM.transcendental ⟨P.content, hc, ?_⟩
  simpa using h

private theorem w816884 {k : Type} [Field k] [DecidableEq k] {P : k[X][X]} {g : ℕ}
    (hP0 : P ≠ 0) (w795580 : w027929 P g) : w027929 P.primPart g := by
  have hc : P.content ≠ 0 := fun h => hP0 (content_eq_zero_iff.1 h)
  refine ⟨(natDegree_primPart P).symm ▸ w795580.1, fun i => ?_⟩
  by_cases hq : P.primPart.coeff i = 0
  · rw [hq, natDegree_zero]; exact Nat.zero_le _
  · have e : P.coeff i = P.content * P.primPart.coeff i := by
      conv_lhs => rw [eq_C_content_mul_primPart P]
      rw [coeff_C_mul]
    refine le_trans (natDegree_le_of_dvd (dvd_mul_left _ _) ?_) (e ▸ w795580.2 i)
    exact mul_ne_zero hc hq

theorem w801024 : w689262 := by
  classical
  intro w107972 w783857 hgen w221939 G G' hlift F₀ F K _ _ _ _ _ _ _ P t y g hC w795580 hM
  set ι := algebraMap F₀ F with hι
  let z : v294081 F₀ F := ⟨⊤, ι.comp (⊤ : Subring F₀).subtype⟩
  have hz : ∀ c, z.val c = ι c := fun c => by
    simp only [v294081.val]
    split_ifs with h
    · rfl
    · exact absurd (Subring.mem_top c) h
  have w799057 : ∀ Γ, w451606 z Γ := fun Γ =>
    ⟨fun _ _ => Subring.mem_top _, fun _ => Subring.mem_top _⟩
  have hspec : spec z P = P.map (mapRingHom ι) := w637527 z ι hz P
  have w229801 : w887255 (spec z P) t y := hspec ▸ hM
  obtain ⟨K₀, _, _, t₀, y₀, hC₀, w140021⟩ :
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀),
        w030724 F₀ K₀ ∧ w887255 P t₀ y₀ := by
    rcases w783857 F₀ P with h | ⟨Γ, hΓ⟩
    · exact h
    · exact absurd w229801 (hΓ F z (w799057 Γ) K t y hC)
  have w675291 : w236986 F K = w236986 F₀ K₀ := by
    obtain ⟨Γ, hΓ⟩ := hgen F₀ K₀ P t₀ y₀ hC₀ w140021
    exact hΓ F z (w799057 Γ) K t y w229801
  have hP0 : P ≠ 0 := fun h => by simpa [h] using w140021.natDegree_pos
  set Q := P.primPart with hQ
  have w083861 : w887255 Q t₀ y₀ := w897291 w140021
  have w049608 : w027929 Q g := w816884 hP0 w795580
  set w457638 := {p : F₀ × F₀ | Q.evalEval p.1 p.2 = 0 ∧ (derivative Q).evalEval p.1 p.2 = 0}
    with w724807
  have w227197 : w457638.encard ≤ (g ^ 2 * (2 * g - 1) : ℕ) := by
    have := w439130.w843312.w184966 F₀ K₀ Q t₀ y₀ g w083861 w049608 (isPrimitive_primPart P)
    exact_mod_cast this
  have w262404 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP0
  set S : Set F₀ := {0} ∪ {a | P.leadingCoeff.eval a = 0} ∪ Prod.fst '' w457638 with hS
  have hroots : {a | P.leadingCoeff.eval a = 0}.encard ≤ g := by
    have e : {a | P.leadingCoeff.eval a = 0} = (P.leadingCoeff.roots.toFinset : Set F₀) := by
      ext a; simp [mem_roots w262404]
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    have h1 := (Multiset.toFinset_card_le P.leadingCoeff.roots).trans (card_roots' _)
    have h2 : P.leadingCoeff.natDegree ≤ g := w795580.2 _
    exact_mod_cast h1.trans h2
  have w963547 : S.encard ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
    calc S.encard ≤ ({0} ∪ {a | P.leadingCoeff.eval a = 0} : Set F₀).encard +
          (Prod.fst '' w457638).encard :=
          Set.encard_union_le _ _
      _ ≤ (1 + g : ℕ∞) + (g ^ 2 * (2 * g - 1) : ℕ) := by
          gcongr
          · exact (Set.encard_union_le _ _).trans (by rw [Set.encard_singleton]; gcongr)
          · exact Set.encard_image_le _ _ |>.trans w227197
      _ = (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by push_cast; ring
  have w704948 : S.Finite := Set.finite_of_encard_le_coe w963547
  have w083233 : (P.map (mapRingHom ι)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective (Polynomial.map_injective ι ι.injective) P
  have hfr : finrank F⟮t⟯ K = P.natDegree := by rw [← hM.natDegree_eq, w083233]
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (by rw [hfr, ← w083233]; exact hM.natDegree_pos)
  have w270743 : ∀ c : F,
      ((fun O : v566686 F K => v080867 O t) ⁻¹' {c}).encard ≤ ((2 * g : ℕ) : ℕ∞) := by
    intro c
    refine ((w107972 F K).2 t hM.transcendental hfin c).trans ?_
    have : finrank F⟮t⟯ K ≤ g := hfr ▸ w795580.1
    exact_mod_cast Nat.mul_le_mul_left 2 this
  set B : Set (v566686 F K) := (fun O : v566686 F K => v080867 O t) ⁻¹' (ι '' S) with hB
  have w896707 : B.encard ≤ G' g := by
    have w539228 : (ι '' S).Finite := w704948.image ι
    have e : ι '' S = (w539228.toFinset : Set F) := (Set.Finite.coe_toFinset w539228).symm
    have h1 := w908050 (fun O : v566686 F K => v080867 O t) w539228.toFinset w270743
    rw [← e] at h1
    have h2 : (w539228.toFinset.card : ℕ∞) ≤ (1 + g + g ^ 2 * (2 * g - 1) : ℕ) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, ← e]
      exact (Set.encard_image_le _ _).trans w963547
    have h3 : 2 * g * (1 + g + g ^ 2 * (2 * g - 1)) ≤ G' g :=
      (v708517 g).trans ((hlift.1.2 g).trans ((w016201 hlift.1 98 (G g)).trans
        (by rw [← Function.iterate_succ_apply]; exact hlift.2 g)))
    calc B.encard ≤ (w539228.toFinset.card : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := h1
      _ ≤ ((1 + g + g ^ 2 * (2 * g - 1) : ℕ) : ℕ∞) * ((2 * g : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * g * (1 + g + g ^ 2 * (2 * g - 1)) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast h3
  refine ⟨K₀, inferInstance, inferInstance, t₀, y₀, B, hC₀, w140021, w675291.symm, w896707, ?_, ?_⟩
  · intro P' t' y' hM'
    obtain ⟨Γ, hΓ⟩ := w221939 F₀ P P' ⟨K₀, inferInstance, inferInstance, t₀, y₀, t', y', w140021, hM'⟩
    obtain ⟨t'', y'', h⟩ := hΓ F z (w799057 Γ) K t y w229801
    exact ⟨t'', y'', w637527 z ι hz P' ▸ h⟩
  · intro O hO a b ha hb
    have w597214 : ∀ c ∈ S, v080867 O t = ι c → False := fun c hc he => hO ⟨c, hc, he.symm⟩
    have ht : t ∈ O.1 := by
      by_contra h
      exact w597214 0 (by simp [hS]) (by rw [w190842 O h, map_zero])
    have hlc : P.leadingCoeff.eval a ≠ 0 := fun h => w597214 a (by simp [hS, h]) ha.symm
    have w630299 : O.1.valuation (t - algebraMap F K (ι a)) < 1 := by
      rw [ha]; exact w371357 O ht
    have w744548 : ∀ c : F₀,
        (P.map (mapRingHom ι)).leadingCoeff.eval (ι c) = ι (P.leadingCoeff.eval c) := by
      intro c
      rw [leadingCoeff_map_of_injective (Polynomial.map_injective ι ι.injective), coe_mapRingHom,
        eval_map, eval₂_at_apply]
    have hy : y ∈ O.1 := by
      by_contra h
      have := w439130.w843312.w798481.w784222.w173112 O.2 hM.root ht h w630299
      rw [w744548, map_eq_zero] at this
      exact hlc this
    have hyb : O.1.valuation (y - algebraMap F K (ι b)) < 1 := by
      rw [hb]; exact w371357 O hy
    have w888126 : P.evalEval a b = 0 := by
      have := w439130.w843312.w798481.w784222.w577327 O.2 hM.root ht hy w630299 hyb
      rwa [map_mapRingHom_evalEval, map_eq_zero] at this
    have hcont : P.content.eval a ≠ 0 := by
      intro h
      apply hlc
      rw [eq_C_content_mul_primPart P, leadingCoeff_mul, leadingCoeff_C, eval_mul, h, zero_mul]
    have w554068 : Q.evalEval a b = 0 := by
      rw [eq_C_content_mul_primPart P, evalEval_mul, evalEval_C] at w888126
      exact (mul_eq_zero.1 w888126).resolve_left hcont
    have w005096 : (derivative Q).evalEval a b ≠ 0 := fun h =>
      w597214 a (Or.inr ⟨(a, b), ⟨w554068, h⟩, rfl⟩) ha.symm
    obtain ⟨w848696, w474133, ht₀, hy₀, w118429, w490115⟩ := w439130.w843312.w702968
      F₀ K₀ Q t₀ y₀ hC₀ w083861 (isPrimitive_primPart P) a b w554068 w005096
    exact ⟨⟨w848696, w474133⟩, w727970 _ ht₀ w118429,
      w727970 _ hy₀ w490115⟩

end w387988.w897473
