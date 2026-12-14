import P.M69550
import P.M39453

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T.H
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
open w643685 (w134706)
open w643685.P w418758
open Polynomial (aeval)
theorem w316937 (R k : ℕ) : w134706 (k * R) ((R : ℂ) ^ k) := by simpa using int (B := k * R) (R ^ k) (by simpa using w919658 R k)
theorem w796393 {x a : ℝ} {c : ℕ} (w838305 : 2 ≤ x) (h : a ≤ x ^ c) (E : ℕ) : a + E ≤ x ^ (c + E + 1) := by
  have x1 := one_le_two.trans w838305
  have : (E : ℝ) ≤ x ^ E := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two w838305 E)
  rw [pow_succ]
  nlinarith [pow_le_pow_right₀ x1 (Nat.le_add_right c E), pow_le_pow_right₀ x1 (Nat.le_add_left E c), one_le_pow₀ (n := c + E) x1]
theorem w321575 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (β : Matrix ι ι ℤ) {X : ℝ} (b : Matrix κ κ ℂ)
    (h : ∀ x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ X) (hb : spectrum ℂ b ⊆ spectrum ℂ (β.map (Int.cast : ℤ → ℂ))) :
    b.det ≠ 0 ∧ w134706 (Fintype.card κ * (X + Fintype.card ι)) b.det := by
  have m : ∀ x, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) ↔ Polynomial.aeval x β.charpoly = 0 := fun x => by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.eval_map_algebraMap, ← charpoly_map]; rfl
  have k : ∀ x ∈ b.charpoly.roots, x ∈ spectrum ℂ (β.map (Int.cast : ℤ → ℂ)) := fun x hx =>
    hb (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx))
  rw [det_eq_prod_roots_charpoly, ← b.charpoly_natDegree_eq_dim, ← IsAlgClosed.card_roots_eq_natDegree]
  generalize b.charpoly.roots = s at k
  induction s using Multiset.induction_on with
  | empty => simpa using v122109
  | cons a s ih =>
    obtain ⟨w674330, w399631⟩ := ih fun x hx => k x (Multiset.mem_cons_of_mem hx)
    have w488808 := k a (Multiset.mem_cons_self _ _)
    rw [Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm]
    have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    obtain ⟨L, l1, -, w079641⟩ := w643685.w236984.v485831 (y := Fintype.card ι) (β.charpoly_monic.map (algebraMap ℤ ℂ)).ne_zero
      (fun i => by rw [Polynomial.coeff_map]; exact intCast_mem _ _) ((Polynomial.eval_map_algebraMap _ _).trans ((m a).1 w488808)) (by
        rw [β.charpoly_monic.natDegree_map, charpoly_natDegree_eq_dim]; linarith [w643685.w720762 (Fintype.card ι)])
    exact ⟨mul_ne_zero (h a w488808).1 w674330, mul (.v376620 ⟨⟨_, β.charpoly_monic, (m a).1 w488808⟩, fun σ => (h (σ a) ((m _).2
      ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom a _).trans (by rw [(m a).1 w488808, map_zero])))).2.trans (by
        linarith [w643685.w720762 (X + Fintype.card ι)])⟩ l1 w079641 (by
          linarith [w643685.w720762 (X + Fintype.card ι), (norm_nonneg a).trans (h a w488808).2])) w399631⟩
theorem v939934 : w643685.w015360 → w507837 → w643685.w007594 := fun w456816 cf g => by
  obtain ⟨c₀, r, w575353, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, w456816⟩ := w456816 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, w456816⟩ := w456816 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3) + (r * (g * (g + g)) + 2 + r) + 1,
    fun τ hτ τ' hτ' φ N B Λ hB ⟨w425015, ⟨q₀, q0, w278414, hq⟩, w723876, w162877⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : v886128 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := w633778 hτ.1 hτ'.1 (X := w994896.w871141 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← w345741, hF, w946478, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : w994896.w871141 F' * w073643 τ' = w073643 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, w674330, w399631, -⟩ := (w550940 g).1 τ hτ
    obtain ⟨-, w630743, w367541, -⟩ := (w550940 g).1 τ' hτ'
    have c1 : w994896.w093127 F * w040329 τ = w040329 τ' * w994896.w093127 F := by rw [← w510758, hF, w310661, smul_mul_assoc, mul_smul_comm, w162877]
    have c2 : w814766 τ * w994896.w093127 (F' * F) = (w994896.w093127 F)ᴴ * w814766 τ' * w994896.w093127 F := by
      rw [w814766, w814766, ← eq_neg_of_add_eq_zero_left w674330, ← eq_neg_of_add_eq_zero_left w630743, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, w879750, w596012]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have w085608 : (w994896.w093127 F).det ≠ 0 := by
      rw [← w510758, hF, w310661, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [w425015, q0.ne']
    obtain ⟨w456038, w475049, w303567⟩ := spec w399631 (c2 ▸ w367541.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 w085608.isUnit))) x (by convert hx using 2; exact w779682 _)
    refine ⟨w456038, w475049, w303567.trans ?_⟩
    have : (v886128 (F' * F)).trace = q₀ ^ 2 * w576462 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, w475960, w231131, w231131, w231131, w466126, w851439, hF, w576462]
      simp
      ring
    rw [← w510758, w645496.T.w378253, this]
    have : (q₀ : ℚ) ^ 2 * w576462 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left w723876 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have w669737 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨w456038, w475049, w303567⟩ := sp x hx
    exact ⟨fun h => by simp [h] at w475049, by rwa [← abs_re_eq_norm.2 w456038, abs_of_pos w475049]⟩
  obtain ⟨d1, -, d2⟩ := w966280 _ _ w669737 subset_rfl
  obtain ⟨e1, e2⟩ := w321575 _ (((q₀ : ℂ) • Λ)ᵀ * W) w669737 fun x hx => by
    obtain ⟨v, v0, w573381⟩ := w648953.1 hx
    refine w648953.2 ⟨w073643 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [w073643] using congrFun h (.inr i)), ?_⟩
    change w994896.w871141 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, w573381, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, w560602⟩ := v537254 ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ w499241 g, ∀ i : w529675 g M, w814753 M (v231836 ε ℂ σ) (fun j => i (w221971 ε j).1) = w814753 M σ i ^ r := fun σ h i => by
    rw [w184948 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [v510590])
  obtain ⟨-, t, t0, ht⟩ := (w456816 _ (w739274 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [w184948 ε hτ, Finset.prod_mul_distrib] using
        v227210 Finset.univ _ (fun _ => B) fun k _ => hs (v510590 (w221971 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((w871141 α).toBlocks₂₁ * v231836 ε ℂ τ + (w871141 α).toBlocks₂₂).det = Δ at w560602 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at w560602
  have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
  have w838305 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans w838305
  have w501625 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have w236842 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have w617143 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have w020316 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have w209388 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (v185148 _ _ w838305)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) w020316) (r.cast_nonneg (α := ℝ))]
    have w574720 := (pow_le_pow_left₀ (by positivity) w209388 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have w251368 := w501625.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (v185148 _ _ w838305)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) w574720
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) w575353
  have w024994 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← w560602, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => mono (v587328 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) +
    (2 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁) w575353 (by positivity) ?_) (le_of_eq_of_le (by push_cast; ring) (w796393 w838305 w236842 _))⟩
  · rw [h, zero_pow w575353.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, w024994, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ) + (2 : ℕ))
      (w316937 q₀ (g * r)) ?_) (ht (.inr fun j => i (w221971 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (by
        exact_mod_cast w278414.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · convert mul (v587328 (B := (g * r : ℕ) * (N ^ 3 : ℕ) + (r * (g * (g + g)) : ℕ)) two_pos (by positivity)
      (w560602.symm ▸ mono (pow e2 r) ?_))
      (ht (.inl fun j => i (w221971 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · simp only [Fintype.card_sum, Fintype.card_fin]
      exact le_of_eq (by push_cast; ring)
end w581521.w926680.T.H
