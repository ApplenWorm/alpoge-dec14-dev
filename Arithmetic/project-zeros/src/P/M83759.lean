module

public import P.M62985

@[expose] public section

noncomputable section

namespace w920300.w403676.w650162

open w357961 w357961.v746865 w357961.w904492 Polynomial

theorem w166537 (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem w806981 {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : v746865} {k : ℕ} (F : w831772 A k)

theorem w898236 : F.w237008.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem w338303 (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.w237008 :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem w844962 : F.w237008.natDegree = k := by
  unfold w831772.w237008
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem w787176 (m c : ℕ) :
    ((F.w237008 ^ m * Polynomial.X ^ c) %ₘ F.w237008 ^ (2 * F.w669257)).natDegree < k * (2 * F.w669257) := by
  have w795580 : (F.w237008 ^ (2 * F.w669257)).natDegree = k * (2 * F.w669257) := by
    rw [natDegree_pow, w844962]
    ring
  have hpos : 0 < k * (2 * F.w669257) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.w992836; omega)
  rw [← w795580]
  refine natDegree_modByMonic_lt _ ((w898236 F).pow _) fun h => ?_
  rw [h, natDegree_one] at w795580
  omega

theorem v456568 (m c : ℕ) (h : m ≤ 2 * F.w669257) :
    (F.w237008 ^ m * Polynomial.X ^ c) %ₘ F.w237008 ^ (2 * F.w669257) =
      F.w237008 ^ m * (Polynomial.X ^ c - F.w237008 ^ (2 * F.w669257 - m) *
        ((F.w237008 ^ m * Polynomial.X ^ c) /ₘ F.w237008 ^ (2 * F.w669257))) := by
  have hp : F.w237008 ^ (2 * F.w669257) = F.w237008 ^ m * F.w237008 ^ (2 * F.w669257 - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.w237008 ^ m * Polynomial.X ^ c) /ₘ F.w237008 ^ (2 * F.w669257) = Q
  rw [hp]
  ring

theorem w808708 (m c : ℕ) (h : m ≤ 2 * F.w669257) :
    ((F.w237008 ^ m * Polynomial.X ^ c) %ₘ F.w237008 ^ (2 * F.w669257)) /ₘ F.w237008 ^ m =
      Polynomial.X ^ c - F.w237008 ^ (2 * F.w669257 - m) *
        ((F.w237008 ^ m * Polynomial.X ^ c) /ₘ F.w237008 ^ (2 * F.w669257)) := by
  rw [v456568 F m c h, mul_divByMonic_cancel_left _ ((w898236 F).pow _)]

theorem w554241 {m c d : ℕ} (hd : d ≤ m) :
    F.w237008 ^ d ∣ (F.w237008 ^ m * Polynomial.X ^ c) %ₘ F.w237008 ^ (2 * F.w669257) := by
  rcases le_or_gt m (2 * F.w669257) with h | h
  · rw [v456568 F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((w898236 F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end w920300.w403676.w650162

namespace w920300.w403676.w808617

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w544013 (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.w669257))) ℤ :=
  Matrix.of fun w957165 n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.w237008 ^ m).comp
    (Polynomial.X + Polynomial.C (F.node w957165.2))).coeff w957165.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.w669257))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.w237008 ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.w237008 ^ (2 * F.w669257)).coeff n

theorem w782116 {b m : ℕ} (h : m + b ≤ 2 * F.w669257) (e : ℕ) :
    w544013 F b m * lift F m e = F.w274405 b e := by
  ext w957165 c
  rw [Matrix.mul_apply]
  simp only [w544013, lift, Matrix.of_apply, w831772.w274405]
  rw [w650162.w166537 _ _ _ _ _ (w650162.w787176 F m c),
    w650162.w808708 F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, w650162.w806981 (s := b) ?_ w957165.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (w650162.w338303 F w957165.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem w769907 {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    w544013 F b m' * lift F m e = 0 := by
  ext w957165 c
  rw [Matrix.mul_apply]
  simp only [w544013, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [w650162.w166537 _ _ _ _ _ (w650162.w787176 F m c)]
  obtain ⟨r, hr⟩ := w650162.w554241 F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((w650162.w898236 F).pow _)]
  exact w650162.w806981
    ((pow_dvd_pow_of_dvd (w650162.w338303 F w957165.2) b).mul_right _) w957165.1.isLt

end w920300.w403676.w808617
