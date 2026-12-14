import P.M56439
import P.M09199

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224

theorem w558159 (w606828 : w334258) (w133764 : w800042) (aut : F.w781405) (sys : w777587) : w845030 := by
  rintro g M lv c₀ τ k 𝔥 N₀ v l a₁ O z π ⟨hτ, fd, w655519, rk⟩ n0 a p lp lt v1 w328418 w837908 w641158 w382937 w569478 la
  obtain ⟨𝒯, ⟨M0, d, -⟩, -⟩ := lv.2.1
  have : NumberField k := ⟨⟩
  have w702372 := lp.pos
  have : NeZero l := ⟨w702372.ne'⟩
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 d; omega)
  obtain ⟨S, H⟩ := w113747 sys w702372 hτ n0
  rw [← Nat.cast_mul] at v1
  have w161593 := w325278 O (Dvd.intro_left M rfl) v1
  have v2 : O.valuation 2 = 1 := w325278 O (a := 2) ((Dvd.dvd.trans (by norm_num) d).mul_right l) v1
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π w702372
  have t0 : t ≠ 0 := by rintro rfl; exact w837908 (zero_pow w702372.ne')
  have ta := (w557246.w351632 k w328418).of_pow w702372
  obtain ⟨q, q0, w972854⟩ := w557246.w582881 O (w557246.w351632 k w328418) w837908 w641158
  rw [map_pow] at w641158 w382937 w569478
  have w326395 : O.valuation t < 1 := (pow_lt_one_iff_of_nonneg zero_le' w702372.ne').1 w641158
  obtain ⟨σ, fx, w711549, ne⟩ := w557246.w420516 k (w557246.w329596 aut) O q0 w972854 ta fun b hb e =>
    (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 t0)) w326395 lp.one_lt).not_ge (e ▸ w382937 b hb (e ▸ w326395))
  have pr := w922891 w702372
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one (ξ := σ t / t) (by
    rw [div_pow, ← map_pow, fx _ w328418, div_self w837908])
  have hi1 : ex (1 / l) ^ i ≠ 1 := fun e => ne ((div_eq_one_iff_eq t0).1 (hi ▸ e))
  obtain ⟨u, mk, w144888, κ, hκ⟩ := w606828 g M lv σ c₀ τ hτ τ hτ n0 (fx _ w655519) fun c => fx _ (rk c₀ c)
  have w066048 : 0 < 32 * l ^ 2 := by positivity
  have w238667 : w217070 32 (u 32) 1 := by
    have : 32 ∣ 2 * M := Nat.mul_dvd_mul_left 2 lv.1
    exact w944662 (mk.w555095 _ _ (by omega) this) (w628060 this w144888)
  have cm := w253688 (mk.w555095 (2 * l * l) _ w066048 ⟨16, by ring⟩) (w133764 g σ τ u 𝔥 N₀ v mk
    (.inl (w944662 (mk.w555095 4 32 (by norm_num) (by norm_num)) (w628060 (by norm_num) w238667))) a p _ (by positivity))
  replace w238667 := w944662 (w828437 (mk.w555095 _ _ w066048 (Dvd.intro _ rfl))) w238667
  have w419095 : w886607 (32 * l ^ 2) (u (32 * l ^ 2)) := by
    obtain ⟨m, h1, h2⟩ := mk.mul _ w066048
    have p1 := w922891 w066048
    rw [w504587 w711549 (by
      rw [show ((32 * l ^ 2 : ℕ) : ℂ) = 2 ^ 5 * l ^ 2 by push_cast; ring, map_mul, map_pow, map_pow, v2, w161593]
      simp) p1.pow_eq_one, div_eq_mul_one_div (m : ℂ), w557246.w158689] at h1
    obtain ⟨c, hc⟩ := (p1.zpow_eq_one_iff_dvd (m - 1)).1 (by
      rw [zpow_sub_one₀ (w714227 _), ← h1, mul_inv_cancel₀ (w714227 _)])
    exact w944662 h2 (w557246.w343131.2 ⟨c • J (Fin g) ℤ, by rw [smul_smul, ← hc, sub_smul, one_smul]; abel⟩)
  replace hκ := hκ l _ w066048 dvd_rfl
  generalize u (32 * l ^ 2) = h at *
  obtain ⟨h', -, w399631⟩ := w064147 (K := l) (w628060 ⟨32 * l, by ring⟩ w419095)
  obtain ⟨m, lm, hm⟩ := w128906 lp (by simp; omega) (IsUnit.of_mul_eq_one _ w399631)
  obtain ⟨N, hN⟩ := w557246.w343131.1 (w557246.w677931 lo (A := h ^ (m * l * (8 * M ^ 2)))
    (by rw [w343131] at w238667 ⊢; rw [map_pow, w238667, map_one, one_pow]) (w696348 _ _)
    (by rw [w343131, map_pow, pow_mul, hm, one_pow, map_one]))
  have w240417 : h ^ (m * l * (8 * M ^ 2)) = 1 + (2 * l : ℤ) • (16 : ℤ) • N := by rw [hN]; push_cast; module
  have w685159 : w886607 (2 * l * l) h := w628060 ⟨16, by ring⟩ w419095
  have it : ∀ n x, σ^[n] (v482476 l c₀ τ x) = (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * v482476 l c₀ τ (h ^ n *ᵥ x) := fun n x => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, map_pow, fx _ w655519, hκ, mulVec_mulVec, ← pow_succ',
        ← mul_assoc, ← pow_succ]
  have w617143 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (w922891 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨(16 : ℤ) • N, (i * (m * (8 * M ^ 2)) * a₁ : ℕ), fun e => ?_,
    w833642 w702372 (w240417 ▸ w568830 w685159 _) (w240417 ▸ w880567 w685159 cm _), fun b η D j ⟨w109557, w573381⟩ => ?_⟩
  · have w234606 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
    have w412565 : ¬ l ∣ 8 := fun e => w234606 (e.trans (Dvd.dvd.trans (by norm_num) lv.1))
    exact lp.not_dvd_mul (lp.not_dvd_mul   (fun e => hi1 ((pr.pow_eq_one_iff_dvd i).2 e))
      (lp.not_dvd_mul lm (lp.not_dvd_mul   w412565 fun e => w234606 (lp.dvd_of_dvd_pow e)))) la (Int.natCast_dvd_natCast.1 e)
  · rw [w569478, ← pow_mul, ← pow_mul] at w573381
    obtain ⟨c, s, hs, e⟩ := w050328 (q := v657442 (((16 : ℤ) • N) *ᵥ b) b) (n := m * l * (8 * M ^ 2)) w711549 lp w161593 t0 ta
      (w047800 M0 d w702372 S (fun c => w557246.w351632 k (rk c₀ c)) _) pr.pow_eq_one hi1
      (by rw [hi, div_mul_cancel₀ _ t0]) (by
        have e1 : ∀ x, h ^ (m * l * (8 * M ^ 2)) *ᵥ x = x + (4 * (2 * l) : ℤ) • (4 : ℤ) • N *ᵥ x := fun x => by
          rw [w240417, add_mulVec, one_mulVec, smul_mulVec, smul_mulVec]; module
        rw [it, pow_right_comm, pow_mul', w617143, one_pow, one_pow, one_mul, e1, w557246.w911126 S, ← w557246.w426300 w702372.ne']
        congr 1
        refine w557246.w889756 S (8 * v657442 (N *ᵥ b) η + 8 * v657442 (N *ᵥ η) b + 4 * l * v657442 (N *ᵥ η) η) ?_
        simp only [smul_mulVec, mulVec_add, mulVec_smul, w557246.w549792, w557246.w142327, w557246.w404260, w557246.w732171]
        ring) w109557 w573381
    exact ⟨c, s, hs, by rw [← e]; push_cast; ring⟩

end w810138.w292825
