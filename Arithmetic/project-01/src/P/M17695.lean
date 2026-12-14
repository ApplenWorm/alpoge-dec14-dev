module
public import P.M48802

@[expose] public section

namespace w439130.w611278.v274497
open _root_.w439130.w611278.w681870 _root_.w439130.w611278.Dual _root_.w439130.w611278.w561494 NumberField Module

namespace w458626

theorem w944922 {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero L] {g : ℕ}
    (hB : w135282) {T : Fin g → F} (hT : v359387 L T) : finrank F Ω[F⁄L] = g := by
  obtain ⟨-, hind, w156263⟩ := hB L F g T
  obtain ⟨-, -, D, hD⟩ := w156263 hT
  have hli : LinearIndependent F fun j => KaehlerDifferential.D L F (T j) := by
    by_contra h
    apply hind.1 hT.1
    rw [v489398, (exteriorPower.ιMulti F g).map_linearDependent _ h, smul_zero]
  have w217862 : ⊤ ≤ Submodule.span F (Set.range fun j => KaehlerDifferential.D L F (T j)) := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    rw [hD f]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [finrank_eq_card_basis (Basis.mk hli w217862), Fintype.card_fin]

end w458626

public theorem w461844 :
    w997902 → v306242 → v633830 → w934082 → w746227 → w111287 := by
  intro k hI hD w512847 hL c hc K _ A S hS m hm H hH
  have w365541 : m.w876779 K A.v777681 =
      v489398 K (m.coeff : A.v777681) fun j => (m.coord j : _) := rfl
  have hx := ((k.w566188 K A.v777681 A.dim).1 m).1
  have hrank : finrank A.v777681 Ω[A.v777681⁄K] = A.dim :=
    w458626.w944922 k.w625828 hx
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  suffices h : w249072 m (w170831 K (𝓞 K) (m.w876779 K A.v777681)) (H +
      ((A.dim * ((c A.dim (finrank ℚ K) + 7) * c A.dim (finrank ℚ K)) : ℕ) : ℝ) *
        (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)) by
    refine ⟨h, fun 𝒩 hN => ?_⟩
    rwa [k.w562150 K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim hrank]
  by_cases h0 : A.dim = 0
  · obtain ⟨ψ, w005232, hcov, hB⟩ := w512847 K A m hm h0
    refine hL K A.v777681 w687479 (algebraMap K w687479) ψ w005232 A.dim m 1 H _ one_ne_zero hcov
      (fun c hc s => by simpa using hB c hc s) hH (by simp [h0])
  obtain ⟨_, L, _, W, ι, _, _, G, δ, n, ⟨𝒞⟩, hcard, w463900⟩ := hc K A S hS h0
  obtain ⟨F, _, _, ψ, w005232, hcov, w592256⟩ := hI K A m hm h0
  have hdesc := fun s =>
    hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.v777681) _ F ψ s w005232 hx w592256
  have w718289 : (discr L).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (discr_ne_zero L)
  refine hL K A.v777681 F (algebraMap K w687479) ψ w005232 A.dim m
    (((discr L).natAbs * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _
    (pow_ne_zero _ (mul_ne_zero w718289 (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by simpa [w365541, Function.comp_def] using hdesc s c (w365541 ▸ hc)) hH ?_
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 𝒞.ne
  have hd : ((discr L).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w718289
  have ha := (le_max_left _ _).trans w463900
  have hb := (le_max_right _ _).trans w463900
  have hk : ((Fintype.card ι * δ + 6 : ℕ) : ℝ) ≤ c A.dim (finrank ℚ K) + 6 := by
    exact_mod_cast Nat.add_le_add_right hcard 6
  have h1 := mul_le_mul hk ha (Real.log_natCast_nonneg n) (by positivity)
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul hd (pow_ne_zero _ hn),
    Real.log_pow, Nat.cast_natAbs, Int.cast_abs]
  have key := mul_le_mul_of_nonneg_left (add_le_add hb h1) (Nat.cast_nonneg (α := ℝ) A.dim)
  push_cast at key ⊢
  linear_combination key

end w439130.w611278.v274497
