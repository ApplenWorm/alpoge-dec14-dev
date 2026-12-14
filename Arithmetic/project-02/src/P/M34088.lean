import P.M35730

noncomputable section

namespace w439130.w705092.w494574.v074912

open Set Filter Topology Metric
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

namespace w896159

theorem w343814 {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → v296206 ℂ g n} (h : w887255 M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : w887255 M₁ N e D := by
  obtain ⟨hN, r, hr, hd, w573381, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => w573381 s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem w163730 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {β β' : X → ℝ}
    (h : U.w618655 β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.w618655 β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem w016273 {X : Type} [TopologicalSpace X] {U : w166840 X 0} (hU : U.w712291)
    (β : X → ℝ) : U.w618655 β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem w035689 {g n : ℕ} {M M' : v296206 ℂ g n} (hg : M.w658876 = M'.w658876)
    (he : ∀ p, M.v493246 p = M'.v493246 p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [v296206.v493246, w541206.w569116.c] using this
  have w573381 : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst w573381
  rfl

theorem w774996 {g n : ℕ} (p : v185394 n) (hp : p ∈ (w740608 g n).filter fun p => 0 < p.v668546) :
    p.v668546.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [w740608, Finset.inl_mem_disjSum, w541206.w740608, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inl] at hw ⊢
    have w503105 : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 w503105
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [w740608, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [v185394.v668546, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end w896159

theorem w896159 : w376025 := by
  intro w727006 w436464 w481695 w641148 constant g n k S₀ X _ U M ψ hg hU hψ w245098 w365541 w121828
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → v296206 ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have w264725 : ∀ x, (M' x).w232148 S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact w365541 x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact w365541 x₀ hx₀
  have w768060 : ∀ p, U.w418478 fun x => (M' x).v493246 p := fun p =>
    (w727006.w998366 k X U hU.1).2.2.1 _ _ (w245098 p) fun x hx => by simp only [hM' x hx]
  have w691869 : ∀ σ, U.w650034 σ → ∃ N e D, w887255 (M' ∘ σ) N e D ∧ w253765 σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := w121828 σ hσ
    exact ⟨N, e, D, w896159.w343814 hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have w541956 : ∀ C : w166840 X 1, C.w169128 → (∀ f, U.w418478 f → C.w418478 f) →
      (∀ σ, C.w650034 σ → U.w650034 σ) →
        w807706 C ψ (fun p x => (M' x).v493246 p) (fun p => p.v668546.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => w481695 g n S₀ X C M' ψ hg hC (fun p => hm _ (w768060 p)) w264725
      fun σ hσ => w691869 σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact w896159.w016273 hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (w740608 g n).filter (fun p => 0 < p.v668546),
        (fun p x => (M' x).v493246 p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨w573381, -, hn, -⟩, -⟩, hi⟩ := w365541 x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := w436464.w634955 ℂ g (M x).tow569116 hg w573381
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [w541206.w767092, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [v185394.v668546, Sum.elim_inl]; omega⟩)
      simpa [v296206.v493246] using this
    refine w896159.w163730 (w641148 k (small g) (∑ i ∈ S₀, i) X (v185394 n) U ψ
      (fun p x => (M' x).v493246 p) (fun p => p.v668546.toNat)
      ((w740608 g n).filter fun p => 0 < p.v668546) hU hψ w768060 (Nat.factorial_pos _)
      w896159.w774996 hnz w541956 ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, v296206.v296260, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (v185394 n) U ψ (fun p x => (M' x).v493246 p)
      (fun p => p.v668546.toNat) hU w768060 (w481695 g n S₀ X U M' ψ hg hU.1 w768060 w264725 w691869) hle
    refine ⟨M x₀, fun x hx => w896159.w035689 ?_ fun p => ?_⟩
    · exact (w365541 x hx).1.1.2.2.2.trans (w365541 x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end w439130.w705092.w494574.v074912
