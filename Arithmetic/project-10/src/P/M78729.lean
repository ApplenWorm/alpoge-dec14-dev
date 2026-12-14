module
public import P.M20256

public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma w282218 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma w363669 (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : w455211 W P) : w455211 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [w282218, h1], by simp [w282218, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma w198422 (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : w723598 W P Q S) :
    w723598 (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, w911673⟩ := h
  refine ⟨l.map f, n.map f, by simp [w282218, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) w911673

private lemma w904062 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : w455211 W P) :
    w455211 W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma w585058 (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma w166000 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : w224765 W P φ) :
    w224765 W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : w735418 W (expand q hq P.1, expand q hq P.2) = expand q hq (w735418 W P) := by
    simp [w735418, expand_C, map_ofNat]
  rw [hu, w585058, w585058, ← h2, map_mul]
  ring

end Maps

section w206550

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def w565347 (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, w551079 W P φ ∧
    v760179 (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma w560632 : w565347 W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma w565347.w364845 (hT : w150467) (hL : w469039) (hE : w761181)
    (hC : w715200) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : w565347 W p ι φ R) (h₂ : w565347 W p ι ψ S) :
    w565347 W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, w403273⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have w097701 := w363669 (Int.castRingHom ℚ) hT'
  have w463900 := hL ℚ _ _ _ _ φ ψ (w363669 _ hP) (w363669 _ hQ) w097701
    (w198422 _ hcol) hφ hψ
  have w630199 := w363669 (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ w630199).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (w363669 _ hP) (w363669 _ hQ)
    w630199 (w198422 _ hcol) hPR w403273 hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', w463900⟩, hU' ▸ hU⟩

private lemma w565347.v480196 (hT : w150467) (hL : w469039) (hE : w761181)
    (hC : w715200) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : w565347 W p ι φ R) : w565347 W p ι (-φ) (-R) := by
  simpa using h.w364845 hT hL hE hC hι (w560632 W p ι)

private lemma w565347.add (hT : w150467) (hL : w469039) (hE : w761181)
    (hC : w715200) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : w565347 W p ι φ R) (h₂ : w565347 W p ι ψ S) :
    w565347 W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.w364845 hT hL hE hC hι h₂).v480196 hT hL hE hC hι)

private lemma w565347.v298397 (hT : w150467) (hL : w469039) (hE : w761181)
    (hC : w715200) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : w565347 W p ι φ R) (m : ℤ) : w565347 W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using w560632 W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.v480196 hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma w565347.v891008 (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : w565347 W p ι φ R) :
    w565347 W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨w904062 p hp hP, ?_⟩, ?_⟩
  · simpa using w166000 p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma w565347.deep (hD : w598509) {ψ : ℚ⟦X⟧} (h : w565347 W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma w120877 (hT : w150467) (hL : w469039)
    (hE : w761181) (hC : w715200) (hG : w764835) (hB : w665681)
    (hD : w598509) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : w551079 W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-w083312 W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      w264385 W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have w248363 := w363669 (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ w248363).1
  have h0 : w565347 W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.v891008 F hF
  have h2 := h1.v891008 F hF
  have hc : w565347 W p ι _ (w552107 (W.map (Int.castRingHom (ZMod p))) F p
      (-w083312 W p) (w264385 W p) R) :=
    ((h0.v298397 hT hL hE hC hι p).add hT hL hE hC hι
      (h1.v298397 hT hL hE hC hι (-w083312 W p))).add hT hL hE hC hι
      (h2.v298397 hT hL hE hC hι (w264385 W p))
  have hz : w552107 (W.map (Int.castRingHom (ZMod p))) F p (-w083312 W p)
      (w264385 W p) R = 0 := by
    by_cases w373821 : (p : ℤ) ∣ W.Δ
    · simpa [w264385, w373821] using (hB W p w373821).2 K F hF R
    · have hε : w264385 W p = 1 := by simp [w264385, w373821]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [w552107]
      have w592256 := (hE (ZMod p) K _ ι hι _ w248363).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p w373821).2 K F hF x y hxy w592256
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize w552107 _ F p (-w083312 W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (w363669 _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end w206550

private lemma w107057 (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-w083312 W p) • PowerSeries.expand p hp φ +
      w264385 W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then w083312 W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then w264385 W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem w842193 : w607949 := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := w120877 hT hL hE hC hG hB hD hι F hF hP n
  rwa [w107057] at this

end w387988
