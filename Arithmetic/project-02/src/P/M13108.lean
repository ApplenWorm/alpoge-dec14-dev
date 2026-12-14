import P.M87238

namespace w439130.v240138
open w563048.V IsLocalRing w827953

theorem w868934 (h : w142907) : v791290 := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν w641148 w131407
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ w037300 W f, 2 * V₀.g - 2 + ν.w156835 V₀ ≤ 0 := by
    by_contra! c
    exact w131407 c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have w361913 := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.w538610 j).1 = V₀ with hM
  have w636913 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.w538610 j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [w984841.w156835, w984841.v259673, hA, hM]
  obtain ⟨b, b', hb, mb', l, w011662⟩ : ∃ b b' : v782116 L W, b.1 = V₀ ∧ b'.1 ∈ w037300 W f ∧ b.v807956 f = b'.v807956 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have w717726 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.w256846 j)
    rw [← e, finsum_mem_singleton] at w361913
    rw [eA, w717726, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => w011662 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have w427540 := (w636913 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, w427540⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.v807956 f = c'.v807956 f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.v807956 f = d.v807956 f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => w011662 (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, w427540, c, (w636913 _).2 ⟨a, p⟩, c', (w636913 _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, w040329, keep, w481399, one⟩ := w606717 h hW ν h₀ mb' w011662 g₀ self
  have w382937 : ∀ V, V ∈ w037300 W x ↔ V ∈ w037300 W f ∧ V ≠ V₀ := fun V => by rw [w040329]; rfl
  have sum : ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ w037300 W x, (2 * V.g - 2) := by
    rw [w040329]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, w040329 ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have w871664 : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((w636913 _).2 ⟨a, p⟩) _ w427540
    have w338154 := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have w098071 : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.w538610 j).1 = V₀ then b' else ν.w538610 j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (w098071 c).1 a
      exact (w382937 _).2 ⟨ν.on c a, fun p => a' (.inl (w871664 c a p))⟩
    · split_ifs with p
      · exact (w382937 _).2 ⟨mb', w011662⟩
      · exact (w382937 _).2 ⟨ν.w256846 j, p⟩
    · obtain ⟨a, a'⟩ := (w098071 c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (w098071 _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (w098071 _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [w338154 _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (w481399 j)), w481399 j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have w098071 : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [w636913]
    have w717726 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.w538610, tr, fun c a => (w382937 _).2 ⟨ν.on c ((w098071 c).1 a).1, ((w098071 c).1 a).2⟩,
      fun j => (w382937 _).2 ⟨ν.w256846 j, fun p => by simpa [w717726] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((w098071 _).1 a).1, ν.inj, w481399, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((w098071 c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨w225860, d₀⟩ := (w636913 d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d w225860
        exact ⟨d', (w098071 _).2 ⟨p', fun s => q' (self _ p' _ w225860 s d₀ r')⟩,
          fun e => nd (self _ w225860 _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (w098071 _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end w439130.v240138
