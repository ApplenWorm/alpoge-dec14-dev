module
public import P.M87300

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v786994
open NumberField Module w351061 Filter MvPolynomial

private theorem w110889 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : w693344 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem w875031 {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (w693344 d₀ u) = w693344 d (j ∘ u) := by
  unfold w693344
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem w886532 : w926339 := by
  intro value points relation constants w204647 frames w130639 gate 𝒮 X B _ ξ hξ ε hε
  have w632629 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, w632629] with i h1 w513829 b
    have w083319 : ∀ β, w693344 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [w083319, h1, w440787]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le w513829
  classical
  have w713276 : ∀ β k, ξ β k ≠ 0 := fun β k => w110889 (hξ β) k
  obtain ⟨K₀, w201584, w568429, j, w568087, T₀, y₀, w467254, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨w545084, w403120⟩ : ∃ w545084 : B → Fin X.s → K₀, ∀ β k, j (w545084 β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, w783835, w124060⟩ := w130639 K₀ w568087 X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    w204647 K₀ X.K j w568087 X.κ X.s T₀ D₀ X.D hbasis hκ ⟨w783835, w124060⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have w083319 : ∀ β, j (w693344 D₀ (w545084 β)) = w693344 X.D (ξ β) := fun β => by
    rw [w875031 j D₀ X.D hres]
    congr 1
    funext k
    exact w403120 β k
  have w315680 : ∀ β k, w545084 β k ≠ 0 := fun β k h => w713276 β k (by rw [← w403120 β k, h, map_zero])
  have w783492 : ∀ β, w693344 D₀ (w545084 β) ≠ 0 := fun β h => hξ β (by rw [← w083319 β, h, map_zero])
  let X₀ : v386368 :=
    { K := K₀, κ := w568087, w775708 := w467254, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := w783835, dual := w124060 }
  obtain ⟨S, G, w146114, w903318, w743664, hgate⟩ := gate X₀ hs B w545084 w315680 w783492
  choose w217210 w376090 using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |w217210 g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.w069986 y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => w545084 p.1 p.2) ∪
    Finset.univ.image (fun β => w693344 D₀ (w545084 β))
  have w534912 : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have w815020 : ∀ β k, w545084 β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have w562159 : ∀ β, w693344 D₀ (w545084 β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have w298106 : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have w666240 : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (w146114 y hy)) ρ hρ
  have w806233 : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ w217210 g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => w376090 g
  have w804889 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (w713276 β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', w632629, w298106, w666240, w806233, w804889, hrel]
    with i w333658 w513829 w241623 w691372 w498175 hui w767176 b
  obtain ⟨z, hz⟩ := w333658
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', w596599⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (w693344 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      w449595 (fun β => z.val (w693344 D₀ (w545084 β))) (fun β k => z.val (w545084 β k)) a b' := by
    have e1 : (fun β => z.val (w693344 D₀ (w545084 β))) = fun β => 𝒮.𝔸.val i (X.ι (w693344 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (w562159 β)).2, RingHom.comp_apply, w083319]
    have e2 : (fun β k => z.val (w545084 β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (w815020 β k)).2, RingHom.comp_apply, w403120]
    rw [e1, e2, w596599, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using w241623
  have w712974 : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (w534912 y (w903318 hy))).2]
    exact w691372 y hy
  have w137131 : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |w217210 g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (w534912 g hg)).2]
    refine (w498175 g hg).trans (mul_le_mul_of_nonneg_right ?_ w513829)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |w217210 g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, w152520, w403624, w069535, w189446⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (w534912 g hg)).1) hdisc w712974 w137131 a b' hfz
  have w650175 : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (w534912 _ (w743664 k))).2, RingHom.comp_apply, ← hT]
    rfl
  have w000881 : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← w650175]
    exact w189446
  exact w152520 (w767176 H w403624 w069535 w000881)

end w439130.V.w564828.v786994
