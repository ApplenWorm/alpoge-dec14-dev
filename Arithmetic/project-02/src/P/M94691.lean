module
public import P.M41613
public import P.M35996
public import P.M88644
public import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655 w439130.v875870 w439130.w056610.w637777

namespace w881213

variable {K : Type} [Field K] {n : ℕ}

theorem w713358 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : w032380 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem w583184 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem v201910 [CharZero K] {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : w513250 D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem w604350 [CharZero K] {O : ValuationSubring K} (D : Fin n → Derivation ℚ K K) {u : Fin n → K}
    (h : ∀ l j, D j (u l) ∈ O) : v511422 D u ∈ O := by
  let M : Matrix (Fin n) (Fin n) O := Matrix.of fun l j => ⟨D j (u l), h l j⟩
  have hM : v511422 D u = O.subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [hM]
  exact M.det.2

theorem w462990 [CharZero K] {g g' : ℕ} {z : Fin n → K} (h : g ≤ g') (hz : w678714 g z) : w678714 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => w968506 h (hw l), hgen⟩

theorem w254019 (z : Fin n → K) (l : Fin n) : w854558 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, w081924, -⟩ :=
    w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, w081924 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

theorem w297648 (z : Fin n → K) {b : ℕ} {p : MvPolynomial (Fin n) ℤ} (hp : v992012 b p) :
    w854558 (b + 2) z (aeval z p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, w994600, -⟩ := w951798 (Fin n) (Option (Fin n)) b b p 0
  have h1 : v992012 (b + 1) (-rename some p : MvPolynomial (Option (Fin n)) ℤ) :=
    (w951798 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (rename some p) 0).2.2.2.2.1
      (w586498 (Nat.le_succ b) (w994600 hp some))
  have h2 : v992012 (b + 1) (X none : MvPolynomial (Option (Fin n)) ℤ) :=
    w586498 (by omega) ((w951798 (Option (Fin n)) (Option (Fin n)) 1 1 0 0).2.2.1 none)
  refine ⟨-rename some p + X none, ?_,
    (w951798 (Option (Fin n)) (Option (Fin n)) (b + 1) (b + 1) (-rename some p) (X none)).2.2.2.2.2.1 h1 h2,
    by simp [aeval_rename, Function.comp_def]⟩
  intro h0
  have hmem : (none : Option (Fin n)) ∈ (rename some p).vars := by
    rw [neg_add_eq_zero.mp h0, vars_X]
    exact Finset.mem_singleton_self _
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
  exact Option.some_ne_none j hj

theorem w632158 (z : Fin n → K) (c : K) (H : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim c z) H =
      (optionEquivLeft ℤ (Fin n) H).eval₂ (aeval z).toRingHom c := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, aeval_X]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some]

theorem w832260 {O : ValuationSubring K} {z : Fin n → K} (hz : w032380 O z) {c : K}
    (hc : c ≠ 0) (w573381 : O.valuation c < 1) {Q : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hQ : Q.eval₂ (aeval z).toRingHom c = 0) : O.valuation (aeval z Q.trailingCoeff) < 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Q.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hk ▸ hd)
  have h0 : Q.trailingCoeff = Q'.coeff 0 := by
    have h := Polynomial.coeff_mul_X_pow Q' k 0
    rw [zero_add] at h
    unfold Polynomial.trailingCoeff
    rw [← hk, hQ', mul_comm, h]
  have h1 : Q'.eval₂ (aeval z).toRingHom c = 0 := by
    rw [hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hQ
    exact (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ hc)
  have h3 : Q'.eval₂ (aeval z).toRingHom c =
      (Q'.divX).eval₂ (aeval z).toRingHom c * c + (aeval z).toRingHom (Q'.coeff 0) := by
    conv_lhs => rw [← Polynomial.divX_mul_X_add Q']
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have h4 : (aeval z).toRingHom Q.trailingCoeff = -(c * (Q'.divX).eval₂ (aeval z).toRingHom c) := by
    rw [h0]
    linear_combination h1 - h3
  change O.valuation ((aeval z).toRingHom Q.trailingCoeff) < 1
  rw [h4, Valuation.map_neg]
  exact w583184 w573381
    (eval₂_mem _ (fun r => w713358 hz r) _ ((O.valuation_le_one_iff c).mp w573381.le))

end w881213

open w881213 in
theorem w172954 : w881213 := by
  intro w045178 w184031 G G' w922230 _ w845122 hSA g K _ _ O n z D c w477261 hD hz hc hcs w144612 w254445
  have hG : w767388 G := w922230.1
  obtain ⟨H, w152520, w954584, w528251⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have w307765 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => w152520 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w808703, -⟩ := w951798 (Fin n) (Fin n) g g 0 0
  have w080625 : v992012 g Q.trailingCoeff := hQ ▸ (w808703 H w954584).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp w307765
  have w798831 := w832260 hz hc w144612 (hQ ▸ (w632158 z c H).symm.trans w528251)
  obtain ⟨p, i, hpb, -, w710571, hpu⟩ := w045178 K O n g z Q.trailingCoeff hz hc0 w080625 w798831
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := w951798 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have w083319 : v511422 D z' = aeval z (pderiv i p) := by rw [hz', (w184031 K n D z).1 hD i, v201910 hD]
  have w813916 : O.valuation (v511422 D z') = 1 := w083319 ▸ hpu
  have w751416 : v511422 D z' ≠ 0 := fun h => by rw [h, map_zero] at w813916; exact zero_ne_one w813916
  obtain ⟨w148015, D', hD', hchain⟩ := (w184031 K n D z').2 w751416
  have hg1 : 2 * (g * g + g) + 3 ≤ G^[4] g := by
    have hB : g * g + g ≤ G^[2] g := hG.v707039 (hG.v904578 le_rfl le_rfl) (hG.w016201 1 g)
    have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
    exact hG.v707039 (hG.v904578 (le_trans (by norm_num) h3) hB) (hG.up h3 (by norm_num))
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have w567135 : g₁ ≤ G' g := w922230.le (hg₁ ▸ hg1) (by norm_num)
  have w619423 : G (G (G g₁)) ≤ G' g := w922230.le (i := 3 + 4) (hG.w907279 3 (hg₁ ▸ hg1)) (by norm_num)
  have hpz : w854558 g₁ z (aeval z p) := w968506 (by omega) (w297648 z hpb)
  have w441784 : w854558 g₁ z (aeval z (pderiv i p)) := w968506 (by omega) (w297648 z (hpd hpb i))
  have w721131 : ∀ l, w854558 g₁ z (z l) := fun l => w968506 (by omega) (w254019 z l)
  have w730278 : ∀ l, w854558 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using w721131 l
  have w376300 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using w713358 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨w487726, w795422⟩ := w845122 g₁ K n z z' (w462990 (by omega) w477261) w148015 w730278
  have w493664 : ∀ x ∈ O, w854558 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : w854558 (G (G (G g₁))) z x := (w795422 (G (G g₁)) (hG.w016201 2 g₁) x).2 hxs
    have w023342 : ∀ l, Function.update z' j x l ∈ O ∧ w854558 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, w968506 w619423 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨w376300 l, w968506 w567135 (w730278 l)⟩
    have hmem : v511422 D (Function.update z' j x) ∈ O := w604350 D fun l k => w254445 _ (w023342 l).1 (w023342 l).2 k
    have hinv : (v511422 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, w813916, inv_one])
    have h3 : D' j x = v511422 D (Function.update z' j x) * (v511422 D z')⁻¹ := by
      rw [← (w184031 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ w751416]
    rw [h3]
    exact mul_mem hmem hinv
  have w684042 : O.valuation (z' i) < 1 := by simpa [hz'] using w710571
  obtain ⟨O', w157548, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i w487726 hD' ⟨hz.1, w376300⟩ w684042 w493664
  have hto : ∀ x, w854558 g₁ z x → w854558 (G g₁) z' x := fun x hx => (w795422 g₁ le_rfl x).1 hx
  refine ⟨O', w157548, fun j x hx => ?_, fun x hx => hdom x (hto x (w968506 (by omega) hx))⟩
  have w251112 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (w721131 l))).1 (hz.2 l)
  have w023342 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using w251112 l
  have hmem : v511422 D' (Function.update z j x) ∈ O' := w604350 D' fun l k => hstab k _ (w023342 l)
  have w028842 : v511422 D z' ∈ O' := by rw [w083319]; exact (hdom _ (hto _ w441784)).1 (w713358 hz _)
  rw [← (w184031 K n D z).1 hD j x, hchain]
  exact mul_mem hmem w028842

end w439130.w534333
