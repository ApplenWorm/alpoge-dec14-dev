module
public import P.M34499

@[expose] public section

noncomputable section

namespace w439130.w611278.v160468

open w357961 w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w213494 {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem w244901 [CharP S p] (hW : w592181)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem w900743 : w616992 := by
  intro hW w513829 hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg w696798 D _ x hx hxJ => ?_⟩
  have w167635 : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.w076330 (X l)) = (x j l).coeff 0) ∧ 𝒜.v703907 (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := w513829 p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg w083319 using w167635
  obtain ⟨P, hP, w229202⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.w688782 (f j) i))).coeff 1) f hreg w083319
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [w696798] at hd
    exact_mod_cast hd
  choose Q w640500 w382668 w637628 w075955 using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have w660186 : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [w660186]
      exact ⟨w640500 f, w382668 f, (w637628 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [w660186, w075955 (f j) k (x j) (x' j) (hX j)]
    exact w229202 j
  intro A _ _ y hy w100784
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, w037486⟩ := w513829 p k 𝒞 J 𝒮 𝒜 ρ A y hI w100784
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have w107972 : ∀ f, 𝒮.v080867 xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [w075955 f A y xA hX', w192698.v080867]
    congr 1
    funext i
    rw [ρ.frame_eq, w037486, aeval_X]
  have w579418 : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.w711992, ρ.w376142 φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [w107972, w107972, ρ.w295366, ρ.w295366] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [w660186, w660186]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, w579418 φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, w579418 φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have w514117 : ∀ l, xA (ρ.w076330 (X l)) = (t ^ 𝒞.v668546 l * y l).coeff 0 := fun l => by
        rw [w213494 ht, hX']
      rw [w660186, w075955 f A _ xA w514117, w075955 f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.w688782 f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.v668546, Sum.elim_inl, pow_one, w244901 hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end w439130.w611278.v160468
