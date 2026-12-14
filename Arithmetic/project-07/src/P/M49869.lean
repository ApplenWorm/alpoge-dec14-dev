module

public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve

private theorem w812747 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) : w027482 L = W.Δ := by
  rw [w027482, hL.1, hL.2]
  linear_combination (-1 / 1728 : ℂ) * W.c_relation

private theorem w061784 {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : w266749 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    w526547 W (L.weierstrassP z - W.b₂ / 12) = L.derivWeierstrassP z ^ 2 := by
  rw [L.derivWeierstrassP_sq z hz, hL.1, hL.2, w526547, c₄, c₆]
  ring

theorem w466123 : w396873 := by
  intro w468564 w912555 w251088 W L p T hΔ hL hp hp3 hT
  obtain ⟨φ, hsurj, w441061, hx⟩ := w468564 W L hL
  obtain ⟨t, rfl⟩ := hsurj T
  have hmem (k : ℤ) : (k : ℂ) * t ∈ L.lattice ↔ (p : ℤ) ∣ k := by
    rw [← w441061, ← zsmul_eq_mul, map_zsmul, ← hT, addOrderOf_dvd_iff_zsmul_eq_zero]
  have hmul (k : ℤ) {x : ℂ} (hx : x ∈ L.lattice) : (k : ℂ) * x ∈ L.lattice := by
    simpa [zsmul_eq_mul] using zsmul_mem hx k
  have ht : t ∉ L.lattice := fun h ↦ hp.one_lt.ne'
    (Nat.dvd_one.1 (by exact_mod_cast (hmem 1).1 (by simpa using h)))
  have w167635 : (p : ℂ) * t ∈ L.lattice := by simpa using (hmem p).2 dvd_rfl
  have hnot {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ℂ) * t ∉ L.lattice := by
    rw [← Int.cast_natCast, hmem]
    norm_cast
    exact Nat.not_dvd_of_pos_of_lt (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
  obtain ⟨L', hL'⟩ := w251088 L p t hp ht w167635
  refine ⟨L', fun ω hω ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (hL' ω).1 hω
    have h := add_mem (hmul p hk) (hmul k w167635)
    push_cast at h
    convert h using 1
    ring
  have hinj : Function.Injective fun k : ℕ ↦ (k : ℂ) * t :=
    (mul_left_injective₀ fun h ↦ ht (by rw [h]; exact L.lattice.zero_mem)).comp
      Nat.cast_injective
  set s := (Finset.Ico 1 p).image fun k : ℕ ↦ (k : ℂ) * t
  have hcard : s.card = p - 1 := by rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico]
  have H := w912555 L L' s (fun z hz ↦ (hL' z).2 ⟨0, by simpa using hz⟩)
    (hcard ▸ hp.even_sub_one (by omega))
    (by
      simp only [s, Finset.forall_mem_image]
      exact fun k hk ↦ ⟨(hL' _).2 ⟨k, by simp⟩, hnot hk⟩)
    (by
      simp only [s, Finset.forall_mem_image]
      intro a ha b hb h
      have hab := Int.eq_zero_of_abs_lt_dvd ((hmem (a - b)).1 (by push_cast; rwa [sub_mul]))
        (by rw [Finset.mem_Ico] at ha hb; rw [abs_lt]; omega)
      rw [show a = b by omega])
    (by
      intro z hz
      obtain ⟨k, hk⟩ := (hL' z).1 hz
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hdvd : (p : ℤ) ∣ k
      · exact Or.inl (by simpa using add_mem hk ((hmem k).2 hdvd))
      refine Or.inr ⟨((k % p).toNat : ℂ) * t, Finset.mem_image_of_mem _ ?_, ?_⟩
      · have h0 := Int.emod_nonneg k hp0
        have hlt := Int.emod_lt_of_pos k (by exact_mod_cast hp.pos : (0 : ℤ) < p)
        have w713276 : k % p ≠ 0 := fun h ↦ hdvd (Int.dvd_of_emod_eq_zero h)
        generalize k % (p : ℤ) = r at h0 hlt w713276 ⊢
        rw [Finset.mem_Ico]
        omega
      · rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hp0)]
        have h := add_mem hk ((hmem (k - k % p)).2 ⟨k / p, by rw [Int.emod_def]; ring⟩)
        convert h using 1
        push_cast
        ring)
  rw [← w027482, ← w027482, w812747 hL, hcard,
    Nat.sub_add_cancel hp.one_le, Finset.prod_image fun a _ b _ h ↦ hinj h] at H
  have w728137 : ∏ k ∈ Finset.Ico 1 p, w526547 W ((k • φ t).xRep 0) =
      ∏ k ∈ Finset.Ico 1 p, L.derivWeierstrassP (k * t) ^ 2 := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [← map_nsmul, hx _ (by rw [nsmul_eq_mul]; exact hnot hk), nsmul_eq_mul,
      w061784 hL (hnot hk)]
  have w462571 : W.Δ ^ p = W.Δ ^ (p - 1) * W.Δ := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
  rw [w546650, w728137, Finset.prod_pow, ← pow_mul, ← mul_div_assoc, H, w462571,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hΔ)]

end w387988
