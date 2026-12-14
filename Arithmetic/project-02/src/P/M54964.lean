import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem w978992 (C : w569116 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [w569116.map]
  congr 1

private theorem w293322 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem w011846 (C : w569116 R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.v688623 b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [w569116.v688623, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem w563142 (C : w569116 R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext n
  simp [w011846, w569116.map, map_sum]

private theorem w350031 (C : w569116 R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).w635591 Φ' S = ρ (C.w635591 Φ S) := by
  simp only [w569116.w635591, RingHom.map_det]
  congr 1
  ext a b
  simp [w569116.map, h]

private theorem w970703 (C : w569116 R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).v294300 h = ρ (C.v294300 h) := by
  simp [w569116.v294300, w569116.map, w569116.top]

private theorem w551201 (C : w569116 R g) (hC : C.v225906) (hm : w371391 (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : w371391 (2 * g) (C.v688623 b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.w658876
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.w658876 := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.w730648 h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [w011846, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [w011846, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem w620428 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem w499276 (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem w780106 (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem w552233 (hc : w857110) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, w575226 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem w071499 : w738348 := by
  intro hs w721173 R _ g C S hg w387345 hC
  classical
  have hB := hs.w814691
  by_cases hS : w147810 g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, w573381, w044020, -⟩ := hC'.1
    rw [← w044020]
    exact ⟨w573381.card, w573381.range⟩
  have w295639 : ∀ {T : Type} [CommRing T] (D : w569116 T g), D.v225906 → w371391 (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.v225906 := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.w658876 then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨w140745, w412930⟩, -⟩ := hs.root A (2 * g) (CA.v688623 b') (by omega)
    (w620428 hg (w780106 w387345 ι)) (w551201 CA hCA (w295639 CA hCA) b')
  let m0 := CA.w635591 Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let w473844 := CA.map κ
  have w686387 : w473844.v225906 := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨w550791, w637663, w592778⟩ := w552233 hs.w700253 w140745 κ
  have w874352 : IsUnit (w473844.w635591 w550791 S) := by
    rw [w350031 CA Φ w550791 κ S w592778]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', w411446, w444808, w878197⟩ := (hs.move L g w473844 1 w550791 S w686387 w637663 hS).1 w874352
  have w598901 : w473844.w864198 S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, w411446, w444808, w550791, w878197, ?_⟩
    · have hh' : h.1 ∈ C.w658876 := hh
      simp [b', hh']
    · rw [w563142 CA b' κ, w592778, w412930, w293322]
  have w862524 := (w721173 L g w473844 hg (w780106 w387345 (κ.comp ι)) w686387).1 S _ C' w598901
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.w658876 then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.v294300 (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.v511422, fun R' _ _ ρ b => ?_⟩
  let w155750 : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have w611728 : C.map ρ = CA.map w155750 := by
    rw [w978992, MvPolynomial.eval₂Hom_comp_C]
  have w000881 : ∀ p : A, p.eval₂ ρ b = w155750 p := fun p => rfl
  have hX : ∀ h, w155750 (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [w000881]
  have hP : (∀ i : Fin (4 * g), w155750 (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → w155750 (num (C'.v294300 h)) = 0 := by
    rw [w499276 (g := g) (fun n => w155750 (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.w658876
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) → w155750 ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.w658876 <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = w155750 → (∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) →
      (C.map ρ).w864198 S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := w862524.2.2 R' ψ
    have e1 : w473844.map ψ = C.map ρ := by
      rw [w611728, ← hψ]
      exact w978992 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (w155750 m0) → ∃ ψ : L →+* R', ψ.comp κ = w155750 := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have w317706 : ∀ ψ : L →+* R', ψ.comp κ = w155750 → ∀ z, ψ z * w155750 (den z) = w155750 (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have w073530 : IsUnit (w155750 m0) → ∀ z, IsUnit (w155750 (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have w083319 : ∀ ψ : L →+* R', (C'.map ψ).v511422 = ψ C'.v511422 := fun ψ =>
    ((hB L g C' w411446).2.2.2.2.2.1 R' ψ).2.1
  have w473837 : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).w658876 ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.w658876 ↔ _
    rw [w444808]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', w050337⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0 := w050337.1.1
    obtain ⟨-, hv'', hS'', w062325, hi'', w417329⟩ := w050337.1
    obtain ⟨w248082, w165672, w120671⟩ := w552233 hs.w700253 w140745 w155750
    have w044520 : (C.map ρ).v688623 b = (CA.v688623 b').map w155750 := by
      rw [← w563142, hb' H, ← w611728]
    have w949568 : (C.map ρ).v225906 := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : w248082 = w062325 := (hs.root R' (2 * g) ((C.map ρ).v688623 b) (by omega)
      (w620428 hg (w780106 w387345 ρ)) (w551201 _ w949568 (w295639 _ w949568) b)).unique
      ⟨w165672, by rw [w044520, w120671, w412930, w293322]⟩ ⟨hi''.1, w417329⟩
    have hu : IsUnit (w155750 m0) := by
      rw [← w350031 CA Φ w248082 w155750 S w120671, ← w611728, heq]
      exact (hs.move R' g (C.map ρ) 1 w062325 S w949568 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((w721173 R' g (C.map ρ) hg (w780106 w387345 ρ) w949568).1 S b _ (key ψ hψ H)).2.1 C'' w050337.1
    subst hC''
    obtain ⟨-, hN, w513829⟩ := w050337
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← w317706 ψ hψ, ← w083319]
      exact w513829.mul (w073530 hu _)
    · have := hN.2 h hh ((w473837 ψ h).2 hS')
      change (C'.map ψ).v294300 h = 0 at this
      rw [w970703] at this
      rw [← w317706 ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, w513829⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [w862524.1, w293322]
    · change (C'.map ψ).v294300 h = 0
      rw [w970703]
      have := hE h hh ((w473837 ψ h).1 hS')
      rw [← w317706 ψ hψ] at this
      exact (w073530 hu _).mul_left_eq_zero.mp this
    · rw [w083319]
      rw [← w317706 ψ hψ] at w513829
      exact isUnit_of_mul_isUnit_left w513829

end w439130.w705092.w541206.v476208
