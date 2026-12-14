import P.M97992
import P.M93307

set_option autoImplicit false
noncomputable section
namespace w399838.M.w669762
open w581521 w581521.v977017 w581521.v977017.w669762 w399838.K.w669762 NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance w682713 (b : ℕ) : NumberField (w976467 b) := {}
theorem w265890 (b : ℕ) : Normal ℚ (w976467 b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(w039467 h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance w008905 (b : ℕ) : @IsGalois ℚ _ (w976467 b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (w976467 b) _ DivisionRing.toRatAlgebra _ (w265890 b)
theorem w300649 (w702372 : l ≠ 0) (h : l ≤ b) : ∃ ζ : w976467 b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l w702372
  ⟨⟨_, w355405 ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero w702372) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (w976467 b).val) r Subtype.val_injective⟩
theorem w257190 (h : 4 ≤ b) : IsTotallyComplex (w976467 b) := (w300649 four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem w321441 (h : 4 ≤ b) : K.w669762.v080436 b 6 (finrank ℚ (w976467 b)) ∧ K.w669762.v080436 b 151 (w841755 (w976467 b)) := by
  have := (v537254 K.v783589.w085240 h (w230733 b).toFinset fun z => (w230733 b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.w669762.v080436 b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).v376620 (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem w803364 {i j c x : ℕ} (h : K.w669762.v080436 b j c) (k : K.w669762.v080436 c i x) : K.w669762.v080436 b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem v407508 (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.w669762.v080436 b (700 * e) b' ∧ ∃ i φ, w463224 (w878349 (w976467 b) b) (w878349 (w976467 b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, w790028 subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have w779527 := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := w300649 p.ne_zero lb
    have := w257190 h
    obtain ⟨d, m⟩ := w321441 h
    have o : K.w669762.v080436 b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.v376620 lb))).add ((((((m.mul (o.add m).v236714).add (o.v376620 (b := 1) (by omega))).pow (o.v376620 lb)).pow d)).mul (d.pow d))
    generalize hc : b + w841755 (w976467 b) + _ + _ = c at t
    obtain ⟨i, φ, w066881⟩ := w189682 (K := w976467 c) (n := b + w841755 (w976467 b)) (k := k) (inclusion (w838905 (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : w976467 b) : ℂ) p.pos
        obtain ⟨m1, w066881⟩ := v182749 γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, w355405 ⟨expand ℤ l (minpoly ℤ (γ : w976467 b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((w976467 b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(w066881 _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, w894543⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (w803364 t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((w790028 (w151650 (by omega))).comp w066881).comp (w790028 (w151650 (by omega)))).comp w894543⟩

theorem w617739 (g : w265480 F) : w568767 F := by
  intro R L _ _ m w641148 le z w566685 p q lt V _ h s w w965897 w857491
  have w641148 : 65536 ≤ R := w641148
  obtain ⟨e, e0, e1, k⟩ := w765904 L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := w976467 (R + e)) (n := R + e) (k := k) (inclusion (le.trans (w838905 (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, w066881⟩ := v407508 e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := w321441 (b := R) (by omega)
  obtain ⟨d', n'⟩ := w827812 (inclusion le).toRingHom
  have o : K.w669762.v080436 R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.v376620 w566685).pow (d.v376620 d')).mul ((o.v376620 (b := 2) (by omega)).pow ((n.v376620 n').v236714.pow (d.v376620 d')))).v376620 e1
  have y := (o.add ((o.v376620 (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((w803364 (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.w636913 (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp w066881) q (u.trans_lt lt) (w473141 (w976467 b).val.toRingHom q ⟨V, h⟩ fun a => w022247 s u a a.2)
    ⟨w, w965897.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le w857491)))⟩ w857491

theorem tor (g : w265480 F) (w072722 : w909851 F) : w804198 (w733626 F) := by
  intro D c 𝔱 m R w774495 z w566685 p q lt V h _ s
  obtain ⟨e, al, he⟩ := w072722 D c 𝔱 R w774495
  have ch := g.v157470 w774495.1.1
  have n := w774495.1.2.1.1
  have := w257190 (b := F R) (by omega)
  let j := (w976467 (F R)).val.toRingHom
  have ii : ∀ {a} {x : w976467 (F R)}, w123946 a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.v783589.w085240 _ _ (K.P.w174985 j k)).2.2.2.2.1
  have w807418 : ∀ {x : w976467 (F R)}, w123946 (F R) x.1 → w123946 (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have w223984 := g.v236714 (F (F (F R))) le_rfl
  have y2 := g.mul _ w223984 w223984
  have w501625 := g.mul _ (show m ≤ _ by omega) y2
  refine w192910 w774495.2.1 z e he j (.of fun a i => ⟨e i a, w355405 (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (w746368 j q h (fun v => w617739 g _ (w976467 (F R)) _ (show 65536 ≤ _ by omega) (w838905 (by omega)) (by positivity) w501625 p q (by omega) V h h
      (w022247 s (by omega)) _ v.isMaximal) (fun a => w022247 s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.w939312 ((w807418 (al i a)).up (by omega)) (g.w543616 (fun a i => w807418 (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : w976467 (F R), w123946 (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, w807418 a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, w428288 (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ w060607.w511838 (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.v236714 _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact w428288 (K.P.w174985 j (g.w392811 (K.P.w174985 (σ : w976467 (F R) →+* w976467 (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end w399838.M.w669762
