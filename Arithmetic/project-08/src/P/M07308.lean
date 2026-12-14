module
public import P.M57350

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def w874911 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma w037917 {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    w874911 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * w874911 x y := by
  simp [w874911, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma w207638 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    w874911 (x + y) z = w874911 x z + w874911 y z := by
  simp [w874911]
  ring

private lemma w401366 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    w874911 x (y + z) = w874911 x y + w874911 x z := by
  simp [w874911]
  ring

private lemma w504411 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    w874911 (r • x) y = r * w874911 x y := by
  simp [w874911]
  ring

private lemma w840904 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    w874911 x (r • y) = r * w874911 x y := by
  simp [w874911]
  ring

private lemma w331079 {R : Type} [CommRing R] (x : Fin 2 → R) : w874911 x x = 0 := by
  simp [w874911]
  ring

private lemma w692697 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, w874911 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [w874911] using h0⟩
  · exact ⟨![1, 0], by simpa [w874911] using h1⟩

private lemma w128531 {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : w874911 a b ≠ 0) :
    w874911 (L a) (L b) = c ^ 2 * w874911 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => w874911 x b) hsum
  have h2 := congrArg (fun x => w874911 a x) hsum
  simp only [w207638, w401366, w504411, w840904,
    w331079] at h1 h2
  have w672386 : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, w504411, w840904, hlm, ← w672386]
  ring

private lemma w724615 (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, w629690 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have w977972 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have w376869 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold w629690
  rcases w376869 with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma w571402 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma w052790 (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma w490066 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma v215521 {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem w192685 : w056300 := by
  classical
  intro w309721 hTS w445303 w601432 w447300 F _ _ W p K w v D T hΔ hp w796932 hK hwp w647901 w562429 hT w350974
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s₀, k, hType⟩ := w724615 p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := w445303 p (by omega)
  obtain ⟨ι⟩ := w052790 F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, w245098, -⟩ := w601432 _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := w309721 F W p n s₀ k κ ρ ι τ μ hΔ w796932 hType hκ hρ w245098
  have hprim : IsPrimitiveRoot ζ p := w571402 p ι ζ hζ
  have w537724 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, w490066, map_zero]
  obtain ⟨w592850, w404379⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have w998324 : w592850 ≠ 0 := by
    rintro rfl
    rw [map_zero] at w404379
    have h1 : addOrderOf T = 1 := by rw [← w404379, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := w692697 w592850 w998324
  have hsub : {y | ∃ σ, w037097 K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, w251034, w348897⟩ := w350974 σ hσ
    obtain ⟨t, g, w445839, w789497, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have w649543 : ∀ x, w465311 W σ (e x) = e (L x) := w789497
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (w562429 σ hσ.1 (e x) (w537724 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← w649543, ← hm, v215521]
    have w364312 : L w592850 = (c : ZMod p) • w592850 := by
      apply he.1
      rw [← w649543, w404379, w251034, ← w404379, v215521]
    have w557112 := w037917 t g.1 w592850 b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at w557112
    have hdet' : w874911 (L w592850) (L b) = t * w874911 w592850 b := w557112
    rw [w128531 L hL w592850 (c : ZMod p) w364312 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, w445839.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact w348897
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have w911673 : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans w911673)
  have h3 := w447300 F K w v D p ζ hp hK hwp w647901 hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, w037097 K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end w387988
