module
public import P.M00923
public import P.M88644

public section
noncomputable section
namespace w439130.w250134.w618655.w458500
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V.w618655
open w439130.v896959 (w168457 w627752)

theorem w200685 (hH : w439130.V.v801307.w291650) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, w168457 (x ^ n) ≤ n * w168457 x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, v023688, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := w200685 hH x n
    push_cast
    linarith

theorem w511236 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (w080701.w702044 p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (w080701.w702044 p) p _).not.mpr hp

theorem w181508 {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (w080701.w702044 p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := w511236 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem w983281 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem w962402 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w523075 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : w300491 p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (w199037 p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [w199037, ev, w317477, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem w398737 {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (w959335 M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * w959335) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![w959335, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (w627607 ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [w627607, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [w627607, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [w627607]

theorem w304494 {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, v992012 c (ρ i)) (hE : v992012 g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    v992012 (c + g + a + e + 2) (w627607 ρ E u a e q) := by
  have L := w951798 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, v992012 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → v992012 b P → v992012 b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, v992012 b P → v992012 b Q →
      v992012 (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, v992012 b P → v992012 b' Q →
      v992012 (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have w994600 : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, v992012 b P →
      v992012 b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (w951798 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have w462571 : ∀ (v : ι ⊕ Fin 3) (n : ℕ), v992012 n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (w994600 (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (w994600 hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (w462571 (.inl u) a) (w462571 (.inr 1) e))))

theorem w401970 (hH : w439130.V.v801307.w291650) {F : Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : w168457 y ≤ L) :
    ∃ w959335 : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * w959335 ∧ Algebra.norm ℤ y ≠ 0 ∧
      w168457 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = v023688 (Algebra.norm ℤ y) ∧
      v023688 (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ w168457 w959335 ≤ 2 * finrank ℚ F * L := by
  obtain ⟨w959335, w629826⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : w168457 ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = v023688 (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ w168457 y := ((hH F).2 y y).2.2.2.1
  have hN : v023688 (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have w019828 := ((hH F).2 w959335 y).2.2.2.2.1 hy
  rw [mul_comm, ← w629826, hlh] at w019828
  refine ⟨w959335, w629826, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * w168457 y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end w439130.w250134.w618655.w458500
