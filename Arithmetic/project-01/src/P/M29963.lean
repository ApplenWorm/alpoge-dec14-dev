import P.M45289
import P.M37412
import P.M95000
import P.M72749

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w618655 (w236842)
open w341306.w651187 (w739344 w133788)


theorem w700514 : v119115 → w990209 → w724677 → w623070 → w491795 → w929838 := by
  intro o w802353 ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, w020633, w911673⟩
  obtain ⟨w319233, w405401, h5⟩ := w802353.w205926
  have w841755 := o.w547636
  have sh := o.w988942
  have w733344 := o.w149801
  have w283160 := w802353.w848280
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((w802353.w382273 f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((w802353.w382273 f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + w319233 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A w020633 w020633) w405401) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) w020633) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have w079641 : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 w079641 ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + w319233 σ + (σ + σ + 4)) = w915899
  have w097175 := fun {c : ℕ} (l : c ≤ w915899) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (w283160 c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have w408590 := fun {c : ℕ} (l : c ≤ w915899) => (w283160 0 0 _ 0 c _ 0 r1 hX).2.1.trans (w097175 l hX le_rfl)
  have w838305 : (2 : ℝ) ≤ w236842 w915899 (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (w408590 (c := 2) (by omega))
  have x1 := one_le_two.trans w838305
  have H2 : (1 : ℝ) ≤ w236842 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (w283160 _ 0 _ 0 0 _ 0 r1 hX).1
  have w166225 : c₆ σ * H ^ c₆ σ ≤ w236842 (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (w283160 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (w283160 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (w283160 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (w283160 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (w283160 _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have w204204 : w371974 n d a b (map (algebraMap K L) F) := ((w733344 s N n d a b K F).2 L _).2 hF
  have w656176 := fun w => (((w733344 s N n d a b L _).1 w204204).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (w911673 σ s N n d a b L _ hσ ha (w656176 g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((w841755 s N L _).2.2.2.1 d w204204.w248965).2.1] at hT
  obtain ⟨h, w766643⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← w766643] at hT
  replace hT := fun α => w102184.mono (hT α) w166225
  obtain ⟨D, hD, w795290, hW⟩ := h4 σ s N n d a b L _ hσ ha (w656176 h) _ H2 hT
  obtain ⟨L', _, _, _, w900837, hL'⟩ := w341306.w086277.v343061 _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := w590728.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      v074912 (w236842 w915899 (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := w590728.v224196 ι τ
    have q := ((sh E _).2.2 L' _).1.2 (w590728.w084346 w841755 ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((w733344 s N n d a b L _).2 E _).2 (w656176 h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((w283160 (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← w590728.w719260 K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (w097175 (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, w780697⟩ := w102184.den d2 (zero_le_one.trans x1) z
  have hF' : w371974 n d a b (map (algebraMap K L') F) := ((w733344 s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have w694113 : map (algebraMap L L') (w547636 h.val (map (algebraMap K L) F)) = w547636 h'.val (map (algebraMap K L') F) :=
    w590728.v182749 w841755 ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨w780697 ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := w133788 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.w949426.1 L' O
    exact (o.w356663 s N n d a b L' O _ 1 h' ha hF.pos hF'.w248965 (((o.w043282 s N n d a b K _ F hF.w248965).2.2
      (hG _ (w739344 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← w694113]; exact hW L' O v2)).2 rfl)
  obtain ⟨w747348, w583709⟩ := (w283160 (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have w247127 := w590728.v952775 w838305 (abs_nonneg (discr K : ℝ)) (w097175 (c := w319233 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (w583709.trans (w097175 (by omega) hX le_rfl))) u1 (w795290.trans (w747348.trans (w097175 (by omega) hX le_rfl)))
    (w079641.trans (w283160 w915899 0 _ 0 0 _ 0 r1 hX).1)
  have w187560 : w236842 w915899 (finrank ℚ K) X₀ ≤ w236842 w915899 (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((w841755 s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← w102184.w492187 w841755 h']
  refine w102184.mono ((w911673 σ s N n d a b L' _ hσ ha (((w733344 s N n d a b L' _).1 hF').1 h').1 _ (x1.trans w187560)).1 _ (fun β => ?_)
    (fun i j => w102184.mono (hγ i j) w247127) α) (le_trans ?_ (w283160 w915899 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← w694113, coeff_map]
    exact w102184.mono (w590728.up (hT β) _) ((w097175 (by omega) hX le_rfl).trans w187560)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (w408590 (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end w675311.E
