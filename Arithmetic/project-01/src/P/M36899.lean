module
public import P.M58117
public import P.M90291

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open w439130.V.w564828 w439130.V.w121505.w272880 w439130.V.w121505.w997786 Submodule
open Fintype (card)

theorem w046830 : w272880 := by
  intro w816854 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro w262821 hU hg w573381 hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with w591657
  have hsa : 𝒢.s ≤ a := w262821.1
  have w073567 : a ≤ L := w262821.2.1
  have hX : 2 ≤ X := w262821.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have w350689 : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have w739633 : 20 ≤ w353121 a 2 := by
    unfold w353121
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have w148024 : 20 * w353121 a 2 ≤ w353121 a 4 := by
    rw [show 4 = 2 + 2 from rfl, w609903]
    exact Nat.mul_le_mul_right _ w739633
  have w348897 : w353121 a 1 ≤ w353121 a 2 := w220571 a (by norm_num)
  have w018887 : w353121 a 0 ≤ w353121 a 2 := w220571 a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.w799124 X L₁ x → 𝒢.w799124 X L₂ x :=
    fun h hx => w781718 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.w799124 X L₁ x → 𝒢.w799124 X L₁ y →
      𝒢.w799124 X (L₁ + w353121 a 1) (x * y) := fun h => w919850 hR hsa h hX w350689
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.w799124 X L₁ x → 𝒢.w799124 X L₁ y →
      𝒢.w799124 X (L₁ + w353121 a 1) (x - y) := fun h => w708941 hR hsa h hX w350689
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.w799124 X L₁ (t i)) →
      𝒢.w799124 X (L₁ + w353121 a 1) (∑ i, t i) := fun t h ht => w888360 hR hsa h hX hU.1 t ht
  have w197245 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.w799124 X L (d (𝒢.T j))) → 𝒢.w799124 X L x →
      𝒢.w799124 X (L + w353121 a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (w594278 w262821 le_rfl (by omega)) hx hd
  have w494443 : ∀ i, 𝒢.w799124 X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (w594278 w262821 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have w708459 : 𝒢.v810589 X L 𝒢.D := w836189 hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.w799124 X (L + w353121 a 2) (d (f i)) →
      𝒢.w799124 X (L + 2 * w353121 a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (w494443 i)))
  have w812948 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.w799124 X (L + w353121 a 2) (d (f i))) →
      𝒢.w799124 X (L + 4 * w353121 a 2) (w563317 f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * w353121 a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * w353121 a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have w229532 : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.w799124 X (L + w353121 a 2) (d (f i))) →
      (∀ i, 𝒢.w799124 X (L + w353121 a 2) (d (g i))) → (∀ i, 𝒢.w799124 X (L + w353121 a 2) (d' (f i))) →
      (∀ i, 𝒢.w799124 X (L + w353121 a 2) (d' (g i))) → 𝒢.w799124 X (L + 5 * w353121 a 2) (w893584 f g d d') :=
    fun d d' w641150 w375690 w652073 w245804 =>
    mono (by omega) (hsum (L₁ := L + 4 * w353121 a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * w353121 a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * w353121 a 2) (by omega) (mono (by omega) (w245804 i)) (hq d i (w641150 i))))
        (mono (by omega) (hmul (L₁ := L + 2 * w353121 a 2) (by omega) (mono (by omega) (w375690 i)) (hq d' i (w652073 i))))))
  have hDf : ∀ j i, 𝒢.w799124 X (L + w353121 a 2) (𝒢.D j (f i)) := fun j i => w197245 _ (w708459.2 j) (hU.2 i).1
  have w105040 : ∀ j i, 𝒢.w799124 X (L + w353121 a 2) (𝒢.D j (g i)) := fun j i => w197245 _ (w708459.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.w799124 X (L + w353121 a 2) (v b (f i)) := fun b i => w197245 _ (w573381.2 b) (hU.2 i).1
  have w173606 : ∀ b i, 𝒢.w799124 X (L + w353121 a 2) (v b (g i)) := fun b i => w197245 _ (w573381.2 b) (hg i)
  obtain ⟨nu, u, w762130, w937810⟩ := ((hL ℚ 𝒢 a X L (w594278 w262821 le_rfl (by omega))).2.2 μ v w573381).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with w885043
  have w971667 : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (w937810 (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (w971667 j)
  have w757992 : ∀ j x, 𝒢.w799124 X (L + 2 * w353121 a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + w353121 a 2) (w594278 w262821 (by omega) (by omega))).2.2 _ V w762130).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (w708459.2 j i)) x
    exact mono (by omega) h
  obtain ⟨w912355, hBD⟩ : ∃ w912355 : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, w912355 j b = w893584 f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨w667938, w604542⟩ : ∃ w667938 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, w667938 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w235148, w991179⟩ : ∃ w235148 : Fin 𝒢.s → 𝒢.K, ∀ j, w235148 j = w563317 f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨w964435, w968172⟩ : ∃ w964435 : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      w964435 p j = w912355 j p.1 * w563317 f g (v p.2) - w912355 j p.2 * w563317 f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have w456188 : ∀ k j, 𝒢.w799124 X (L + 7 * w353121 a 2) (w667938 k j) := fun k j => by
    rw [w604542]; exact mono (by omega) (w757992 j _)
  have w441845 : ∀ j, 𝒢.w799124 X (L + 7 * w353121 a 2) (w235148 j) := fun j => by
    rw [w991179]; exact mono (by omega) (w812948 _ (hDf j))
  have w447083 : ∀ p j, 𝒢.w799124 X (L + 7 * w353121 a 2) (w964435 p j) := fun p j => by
    have hB : ∀ b, 𝒢.w799124 X (L + 5 * w353121 a 2) (w912355 j b) := fun b => by
      rw [hBD]; exact w229532 _ _ (hDf j) (w105040 j) (hvf b) (w173606 b)
    rw [w968172]
    exact mono (by omega) (hsub (L₁ := L + 6 * w353121 a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * w353121 a 2) (by omega) (hB _) (mono (by omega) (w812948 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * w353121 a 2) (by omega) (hB _) (mono (by omega) (w812948 _ (hvf p.1))))))
  have w350366 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have w526719 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, w667938 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [w604542]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← w350366 d, Fintype.sum_sum_type]
        simp [w885043, he]
      have := Fintype.linearIndependent_iff.1 w762130.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [w350366 d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have w787767 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, w563317 f g d = ∑ j, w235148 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← w468828, map_sum]
    simp only [map_smul, w468828, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [w991179, mul_comm]
  have w133359 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, w170090 f g d (v b) = ∑ j, w912355 j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, w228931, hBD, mul_comm]
  have w623454 : ∀ e : μ → 𝒢.K, w563317 f g (∑ b, e b • v b) = ∑ b, e b * w563317 f g (v b) := fun e => by
    rw [← w468828, map_sum]
    simp only [map_smul, w468828, smul_eq_mul]
  obtain ⟨w₀, w018595, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have w946140 : w563317 f g w₀ = 1 := by
    simp only [w563317, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, w563317 f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 w018595
    rw [← he, w623454] at w946140
    simp [hcon] at w946140
  have ha₀' : w037375 f g (v a₀) ≠ 0 := by rwa [w468828]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (w037375 f g) := ⟨_, rfl⟩
  have w878389 : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (w037375 f g) := hH
  have w105124 : ∀ d ∈ H, w563317 f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have w728150 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, w667938 k j * d (𝒢.T j) = 0) ∧ ∑ j, w235148 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, w468828, w526719, w787767]
  have w180223 : ∀ d b b', ∑ j, w964435 (b, b') j * d (𝒢.T j) =
      w170090 f g d (v b) * w563317 f g (v b') - w170090 f g d (v b') * w563317 f g (v b) := by
    intro d b b'
    rw [w133359 d b, w133359 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [w968172]; ring
  have w130204 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, w170090 f g d x = 0) ↔
      ((∀ k, ∑ j, w667938 k j * d (𝒢.T j) = 0) ∧ ∑ j, w235148 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, w964435 p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := w829261 (w170090 f g) (w037375 f g) v ha₀' d
    rw [← w878389] at hk
    simp only [w468828] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(w728150 d).1 hd, fun p => by rw [w180223]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(w728150 d).2 hd, hk.2 fun b b' => by rw [← w180223]; exact h (b, b')⟩
  obtain ⟨nR, w656764, w722581, w542348⟩ := ((hL ℚ 𝒢 a X (L + 7 * w353121 a 2)
    (w594278 w262821 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim w667938 fun _ => w235148) w964435)
    (by rintro ((k | _) | p) i; exacts [w456188 k i, w441845 i, w447083 p i]) (fun _ x => x.elim0)
  have w610352 : ∀ d, d ∈ span 𝒢.K (Set.range w656764) ↔ d ∈ H ∧ ∀ x ∈ H, w170090 f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) w656764) = Set.range w656764 := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, w542348, w130204]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have w020529 : 𝒢.v810589 X (L + 8 * w353121 a 2) w656764 := by
    have := w736362 w722581 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have w528178 : ∀ x, w656764 x ∈ H := fun x => ((w610352 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨w912468, w, w343178, w863813⟩ := ((hL ℚ 𝒢 a X (L + 8 * w353121 a 2)
    (w594278 w262821 (by omega) (by omega))).2.2 _ w656764 w020529).2.2 (Fin nu ⊕ Unit) (Sum.elim w667938 fun _ => w235148)
    (by rintro (k | _) i; exacts [mono (by omega) (w456188 k i), mono (by omega) (w441845 i)])
    (by
      intro m x
      have := (w728150 (w656764 x)).1 (w528178 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have w749986 : span 𝒢.K (Set.range (Sum.elim w656764 w)) = H := by
    ext d
    rw [w863813, w728150]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have w732764 : ∀ x, Sum.elim w656764 w x ∈ H := fun x => w749986 ▸ subset_span ⟨x, rfl⟩
  have w441061 : ∀ x, w037375 f g (Sum.elim w656764 w x) = 0 := fun x => by
    rw [w468828]; exact w105124 _ (w732764 x)
  have w148642 := w952360 (w037375 f g) (Sum.elim (Sum.elim w656764 w) fun _ : Unit => v a₀)
    w343178.1 w441061 ha₀'
  have w847326 := w545808 (w037375 f g) W (Sum.elim (Sum.elim w656764 w) fun _ : Unit => v a₀)
    (w749986.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, w434356, w122132, w377473, w718195, w432839, w908715, w287843⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have w004413 : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [w225667 (w037375 f g) b₀ (fun x => by rw [w468828]; exact w718195 x)
      (by rwa [w468828]), w122132, hH]
  have w855481 : ∀ x y, x ∈ H → y ∈ H → w563317 f g ⁅x, y⁆ = w170090 f g x y := fun x y hx hy => by
    rw [w228931]
    exact w816854 𝒢.K κ f g x y (w105124 x hx) (w105124 y hy)
  have w412506 : ∀ y, b₀ (.inl y) ∈ H := fun y => w004413 ▸ subset_span ⟨y, rfl⟩
  have w856312 : ∀ x y, w170090 f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (w855481 _ _ (w412506 _) (w412506 _)).symm.trans (w908715 x y)
  have w800877 : (Matrix.of fun c c' => w170090 f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert w287843 using 2
    ext c c'
    exact (w855481 _ _ (w412506 _) (w412506 _)).symm
  have w854134 : span 𝒢.K (Set.range w656764) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [w300008 (w170090 f g) (b₀ ∘ Sum.inl) w856312 w800877 d, w004413, w610352]
  have w355867 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := w434356.comp _ Sum.inl_injective
  have w219049 : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := w355867.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card w020529.1
    rw [w854134, finrank_span_eq_card w219049] at h1
    simpa using h1.symm
  have w929843 : nR + w912468 = r₀ + c₀ := by
    have h1 := finrank_span_eq_card w343178.1
    rw [w749986, ← w004413, finrank_span_eq_card w355867] at h1
    simpa using h1.symm
  refine ⟨nR, w912468, Sum.elim (Sum.elim w656764 w) fun _ => v a₀, ⟨w148642, ?_⟩, w847326,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (w343178.2 (.inl x) i)
    · exact mono (by omega) (w343178.2 (.inr x) i)
    · exact mono (by omega) (w573381.2 a₀ i)
  · rw [w847326]
    exact hinv
  · show v116952 (span 𝒢.K (Set.range w656764))
    rw [w854134]
    exact w377473
  · intro x
    exact w105124 _ (w732764 x)
  · intro x y
    show w563317 f g ⁅w656764 x, Sum.elim w656764 w y⁆ = 0
    rw [w855481 _ _ (w528178 x) (w732764 y)]
    exact ((w610352 _).1 (subset_span ⟨x, rfl⟩)).2 _ (w732764 y)
  · have key := v121621 (w170090 f g) (Sum.elim w656764 w) w343178.1
      (fun d => by rw [Sum.elim_comp_inl, w749986, w610352]) fun x _ y _ => w692015 f g x y
    convert key using 2
    ext c c'
    exact w855481 _ _ (w732764 (.inr c)) (w732764 (.inr c'))

end w439130.V.w121505
