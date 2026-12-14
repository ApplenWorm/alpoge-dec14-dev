import P.M72798
import P.M14733

open Set Filter Topology Metric

namespace w439130.w705092.w541206

theorem w887255.congr {g N : ℕ} {e : ℤ} {C C₁ D : ℂ → w569116 ℂ g} (h : w887255 C N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), C₁ s = C s) : w887255 C₁ N e D := by
  obtain ⟨hN, r, hr, hd, w573381, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → C₁ (s ^ N) = C (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun j w => (hd j w).mono hsub, fun s hs => w573381 s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (diff_subset_diff_left hsub)).congr fun s hs => ?_, fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem w163730 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {β β' : X → ℝ} (h : U.w618655 β)
    (he : ∀ x ∈ U.Ω, β x = β' x) : U.w618655 β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem w016273 {X : Type} [TopologicalSpace X] {U : w166840 X 0} (hU : U.w712291) (β : X → ℝ) : U.w618655 β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩,
    fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

def w203961 (g : ℕ) : Finset (ℕ × ℕ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc 1 ((4 * g + 2) ^ 2)

theorem w841960 {X : Type} {g : ℕ} (C : X → w569116 ℂ g) (x : X) :
    w462071 C (w203961 g) (small g) x = Real.log (C x).v296260 := by
  unfold w462071 w569116.v296260 w705092.v728589 w772194.w142498
  congr 1
  rw [Finset.sum_coe_sort (w203961 g) fun p => ‖(C x).c p.1 p.2 ^ (small g / p.2)‖ ^ 2]
  refine Finset.sum_nbij' (fun p => (p.1, (p.2 : ℤ))) (fun p => (p.1, p.2.toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, w⟩ h
    simp only [w203961, w740608, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨⟨h.1, by omega, by exact_mod_cast h.2.2⟩, by omega⟩
  · rintro ⟨j, w⟩ h
    simp only [w203961, w740608, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨h.1.1, by omega, Int.toNat_le.2 (by exact_mod_cast h.1.2.2)⟩
  · rintro ⟨j, w⟩ _
    simp
  · rintro ⟨j, w⟩ h
    simp only [Finset.mem_filter] at h
    simp [h.2.le]
  · rintro ⟨j, w⟩ _
    simp only [norm_pow, Int.toNat_natCast, ← pow_mul, mul_comm]

theorem w879483 (w634955 : w304816) {X : Type} [TopologicalSpace X] {n g : ℕ} {U : w166840 X n}
    {C : X → w569116 ℂ g} {G : Finset ℕ} {ψ : X → ℝ} (h : w035260 U C G ψ) :
    w923476 U C (w203961 g) (small g) := by
  refine ⟨Nat.factorial_pos _, fun p hp => ?_, fun x _ => ?_⟩
  · simp only [w203961, Finset.mem_product, Finset.mem_Icc] at hp
    exact Nat.dvd_factorial hp.2.1 (hp.2.2.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · obtain ⟨w573381, -, hn, -, hi⟩ := h.fibre x
    by_contra! h0
    obtain ⟨h1, h2, -⟩ := w634955 ℂ g (C x) h.pos w573381
    refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
    simp only [w767092, Finset.mem_product, Finset.mem_Icc] at hp
    have := h0 (p.1, p.2.toNat) (by
      simp only [w203961, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨by omega, by omega, Int.toNat_le.2 (by exact_mod_cast hp.2.2)⟩)
    rwa [Int.toNat_of_nonneg (by omega)] at this

theorem w657605 (w727006 : v602443) (w634955 : w304816) (w641148 : w801400) (w199536 : w778971) : v755423 := by
  intro g n S₀ X _ U C ψ hg hU hψ w245098 w365541 w121828
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨C', hC', w264725⟩ : ∃ C' : X → w569116 ℂ g, (∀ x ∈ U.Ω, C' x = C x) ∧ ∀ x, ∃ y ∈ U.Ω, C' x = C y :=
    ⟨fun x => if x ∈ U.Ω then C x else C x₀, fun x hx => if_pos hx, fun x => by
      by_cases hx : x ∈ U.Ω
      exacts [⟨x, hx, if_pos hx⟩, ⟨x₀, hx₀, if_neg hx⟩]⟩
  have w002935 : w035260 U C' S₀ ψ := by
    refine ⟨hg, fun x => ?_, fun j w => (w727006.w998366 n X U hU.1).2.2.1 _ _ (w245098 j w) fun x hx => ?_, hψ,
      fun σ hσ => ?_⟩
    · obtain ⟨y, hy, e⟩ := w264725 x
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := w365541 y hy
      exact e ▸ ⟨h1, h2, h3, h4, h5⟩
    · simp only [hC' x hx]
    · obtain ⟨N, e, D, hD, ho⟩ := w121828 σ hσ
      exact ⟨N, e, D, hD.congr (hσ.1.mono fun s hs => hC' _ hs.2), ho⟩
  refine ⟨fun ε hε => ?_, ?_⟩
  · cases n with
    | zero => exact w016273 hU _
    | succ n =>
      refine w163730 (w641148 n g _ X U C' S₀ ψ _ hU w002935 (w879483 w634955 w002935) ε hε) fun x hx => ?_
      rw [Nat.cast_smul_eq_nsmul]
      simp only [Pi.add_apply, Pi.sub_apply, w841960, hC' x hx]
  · rintro rfl hle -
    exact ⟨C' x₀, fun x hx => hC' x hx ▸ w199536 g X U C' S₀ ψ hU w002935 hle x hx x₀ hx₀⟩

end w439130.w705092.w541206
