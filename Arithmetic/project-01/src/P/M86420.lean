import P.M99403
import P.M72489
set_option autoImplicit false
noncomputable section
open MvPolynomial Module NumberField
namespace w341306.w618655
open w909238

def w664246.ex (c c₂ c₃ σ : ℕ) : ℕ := 2 ^ (c₃ + (c₂ * (1 + 1) + c + 1) + 1 + ((6 * σ + 13) ^ σ + (σ + 0 + 1 + (c₂ * (1 + 1) + c + 1) + 1) + 1 + σ) + 1)

theorem w664246.v879687 (w292559 : w087046) {c c₂ c₃ : ℕ → ℕ} (h : Computable c) (h₂ : Computable c₂) (h₃ : Computable c₃) : Computable fun σ => w664246.ex (c σ) (c₂ σ) (c₃ σ) σ := by
  have ad := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((w292559 f g).2 p q).1
  have mu := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((w292559 f g).2 p q).2.1
  have w857491 := fun {f g : ℕ → ℕ} (p : Computable f) (q : Computable g) => ((w292559 f g).2 p q).2.2.1
  have k : ∀ m : ℕ, Computable fun _ : ℕ => m := fun m => Computable.const m
  have i : Computable fun σ : ℕ => σ := Computable.id
  have a := ad (ad (mu h₂ (k (1 + 1))) h) (k 1)
  exact w857491 (k 2) (ad (ad (ad (ad h₃ a) (k 1)) (ad (ad (ad (w857491 (ad (mu (k 6) i) (k 13)) i) (ad (ad (ad (ad i (k 0)) (k 1)) a) (k 1))) (k 1)) i)) (k 1))

theorem w664246.v952775 (w283160 : w899759) {c c₂ c₃ n d σ : ℕ} {N E : ℝ} (w966260 : 1 ≤ N) (w465394 : 0 ≤ E) (hE : E ≤ w236842 c₂ 1 (w236842 c 1 N)) (hn : n ≤ σ) (hd : d ≤ σ) :
    c₃ * w236842 c₂ 1 (w236842 c 1 N) * ((6 * n + 13) ^ n * (d * N * E)) ^ d ≤ (2 * N) ^ w664246.ex c c₂ c₃ σ := by
  have w314287 : 0 ≤ N := zero_le_one.trans w966260
  have p : ∀ x, N ≤ w236842 x 1 N := fun x => (w283160 x 0 1 1 0 N N le_rfl w966260).1
  have mul : ∀ {u v : ℝ} {x y : ℕ}, 0 ≤ v → u ≤ w236842 x 1 N → v ≤ w236842 y 1 N → u * v ≤ w236842 (x + y + 1) 1 N := fun {_ _ x y} v0 hu w573381 =>
    (mul_le_mul hu w573381 v0 (w314287.trans (p x))).trans (w283160 x y 1 1 0 N N le_rfl w966260).2.2.2.1
  have nat : ∀ {k K : ℕ}, k ≤ K → (k : ℝ) ≤ w236842 K 1 N := fun {_ K} h => (Nat.cast_le.2 h).trans (w283160 0 0 1 1 K N N le_rfl w966260).2.1
  have a := ((w283160 c₂ c 1 1 1 N N le_rfl w966260).2.2.2.2.2.2.1 le_rfl).1
  have w824431 : ((6 * n + 13) ^ n : ℝ) ≤ w236842 ((6 * σ + 13) ^ σ) 1 N := by
    have := nat ((Nat.pow_le_pow_left (by omega : 6 * n + 13 ≤ 6 * σ + 13) n).trans (Nat.pow_le_pow_right (by omega) hn))
    push_cast at this
    exact this
  have b := mul (by positivity) w824431 (mul w465394 (mul w314287 (nat hd) (p 0)) (hE.trans a))
  have b' := ((pow_le_pow_left₀ (by positivity) b d).trans (w283160 _ 0 1 1 d N N le_rfl w966260).2.2.2.2.1).trans
    ((w283160 _ _ 1 1 0 N N le_rfl w966260).2.2.1 (Nat.add_le_add_left hd _) le_rfl le_rfl)
  exact mul (by positivity) (mul (w465394.trans hE) (nat (le_refl c₃)) a) b'

theorem w040670 : w087046 → w899759 → w711768 → w625984 → w394098 → w888585 → w531029 → w032391 → w370456 → w476367 := by
  rintro w292559 w283160 w582664 w281353 ⟨f₂, k₂, tm⟩ w733006 ⟨f₃, k₃, w173738⟩ w293067 ⟨f, k₁, ms⟩
  refine ⟨_, w664246.v879687 w292559 k₁ k₂ k₃, fun n d hd F D hF w109557 hD => ?_⟩
  have hc : ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 1 → ∀ (N : ℕ) (F : MvPolynomial (Fin n) K), 0 < N → F.IsHomogeneous d → w085875 N F →
      ∃ g : GL (Fin n) K, ∀ α, v489348 (w236842 (f (n + d)) 1 (N * |(discr K : ℝ)|)) ((subst g.val F).coeff α) := fun K _ _ e N F p q r => by
    have := ms (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) hd K N F p q r
    rwa [e] at this
  have h₂ : ∀ (L : Type) [Field L] [NumberField L] (F : MvPolynomial (Fin n) L) (H : ℝ), finrank ℚ L = 1 → 1 ≤ H → F.IsHomogeneous d → w209013 F → (∀ α, v074912 H (F.coeff α)) →
      ∃ b D : ℕ, 0 < b ∧ 0 < D ∧ (D : ℝ) ≤ w236842 (f₂ (n + d)) 1 H ∧ w733139 d D (w236842 (f₂ (n + d)) 1 H) (C ((b : L) ^ d) * F) := fun L _ _ F H e p q r t => by
    obtain ⟨b, D, w277002, w109557, l, u⟩ := tm (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) (by omega) L F H p q r t
    have u' := u L
    rw [Algebra.algebraMap_self, MvPolynomial.map_id] at u'
    rw [e] at l u'
    exact ⟨b, D, w277002, w109557, l, u'⟩
  have h₃ := w173738 (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _)
  have h₄ := w293067 n
  have hQ := hF.map (Int.castRingHom ℚ)
  obtain ⟨-, s2, w624511, w886459, w407511, w215507, -⟩ := w582664 n ℚ (map (Int.castRingHom ℚ) F)
  obtain ⟨g, hg⟩ := hc ℚ (finrank_self ℚ) D.natAbs _ (Int.natAbs_pos.2 w109557) hQ fun O h => ⟨map (Int.castRingHom O) F, by rw [map_map, RingHom.ext_int (RingHom.comp _ _)],
    w942729 hD ((O.valuation_eq_one_iff _).2 (by
      show O.valuation (D : ℚ) = 1
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rcases abs_choice (D : ℚ) with e | e
      · rwa [e] at h
      · rwa [e, Valuation.map_neg] at h))⟩
  have w966260 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs w109557
  have H1 : 1 ≤ w236842 (f (n + d)) 1 |(D : ℝ)| := w966260.trans (w283160 _ 0 1 1 0 _ 0 le_rfl w966260).1
  simp only [discr_rat, Int.cast_one, abs_one, mul_one, Nat.cast_natAbs, Int.cast_abs] at hg
  obtain ⟨b, E, w277002, w465394, hE, t1, t2, w823203⟩ := h₂ ℚ _ _ (finrank_self ℚ) H1 (w624511 g.val d hQ) (w407511 g (w942729 hD (Int.cast_ne_zero.2 w109557).isUnit)) fun α =>
    ⟨⟨1, one_pos, Nat.cast_one.trans_le H1, by rw [Nat.cast_one, one_mul]; exact (hg α).1⟩, (hg α).2⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : GL (Fin n) ℚ, γ.val = (b : ℚ) • g.val := ⟨Units.mk0 (b : ℚ) (Nat.cast_ne_zero.2 w277002.ne') • g, rfl⟩
  rw [← w886459 _ _ d hQ, ← hγ] at t1 t2 w823203
  have io (y : ℚ) : (∀ O : ValuationSubring ℚ, y ∈ O) ↔ IsIntegral ℤ y := by simpa using w281353.1 ℚ 1 y one_pos
  have t0 : (d * D * E : ℤ) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) w109557) (by omega)
  have w136914 (O : ValuationSubring ℚ) := (w733006 n d ℚ O _ hQ).2.2 γ ((d * D * E : ℤ) : ℚ) hd (intCast_mem O _) (fun α => ⟨by rw [coeff_map]; exact intCast_mem O _, (io _).2 (t1 α) O⟩)
    (by push_cast; exact (w733006 n d ℚ O _ hQ).2.1 _ _ (natCast_mem O E) (low hF hD O)) (by
      rw [mul_comm]
      push_cast
      exact (w733006 n d ℚ O _ (w624511 γ.val d hQ)).2.1 _ _ (mul_mem (natCast_mem O d) (intCast_mem O D)) (t2 O))
  obtain ⟨Q, w087246, w105579⟩ := v152324 t0 fun i j => ⟨(io _).1 fun O => (w136914 O i j).1, (io _).1 fun O => (w136914 O i j).2⟩
  obtain ⟨β, hβ⟩ := h₄ _ _ Q (finrank_fin_fun ℤ) w087246
  obtain ⟨u, hu⟩ := w105579 _ β hβ
  refine ⟨u, fun α => ?_⟩
  have T1 : (1 : ℝ) ≤ |((d * D * E : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs t0
  have w383179 : (1 : ℝ) ≤ (6 * n + 13) ^ n := one_le_pow₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
  have k := (h₃ _ _ ((w624511 γ.val d hQ).map (algebraMap ℚ ℂ)) ((Nat.one_le_cast.2 w465394).trans hE)).2 (((γ⁻¹).val * u.val.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)) _ (w823203 _).1
    (one_le_mul_of_one_le_of_one_le w383179 T1) hu α
  rw [← ((w582664 n ℚ _).2.2.2.2.2.1 ℂ _).1, s2, Units.mul_inv_cancel_left, ← ((w582664 n ℤ F).2.2.2.2.2.1 ℚ _).1, coeff_map, coeff_map, eq_intCast, map_intCast, Complex.norm_intCast] at k
  rw [Int.cast_mul, Int.cast_mul, abs_mul, abs_mul, Int.cast_natCast, Int.cast_natCast, Nat.abs_cast, Nat.abs_cast] at k
  have := k.trans (w664246.v952775 w283160 w966260 (Nat.cast_nonneg E) hE (Nat.le_add_right n d) (Nat.le_add_left d n))
  exact_mod_cast this
end w341306.w618655
