module
public import P.M50162
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.v875870.w961165
open w439130.v875870 w439130.V.w618655

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w424165 hG) h b

private theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem w705692 {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, w107538 j x * D (τ j) := by
  conv_lhs => rw [w959802 w197245 D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem w284637 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, w854558 g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    w854558 (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | w143865
  · exact l.elim0
  let E : w198150 := { K := K, τ := Fin n, y := τ, indep := hτ }
  have w417284 : ∀ b, b ≤ G b := w424165 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (w496146 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → w854558 (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, w143865⟩) (hy ⟨0, w143865⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : w854558 (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : w854558 (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have w023342 : ∀ i k, w854558 (G (G g)) τ (w107538 k (y i)) := by
    intro i k
    have w887369 : E.w889322 (G g) (fun a => w107538 k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change w854558 (G g) τ (w107538 k (τ a))
        rw [w197245 a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (w107538 k) (y i) w887369 (w244170 (w417284 g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => w107538 k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', w705692 w197245 (d l') (y i)]
    rfl
  have w107972 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have w557112 : w854558 (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => w023342 i k
  have w500772 : w854558 (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [w244170 (w417284 _) h1, w244170 (w417284 _) h0]
    · exact w023342 i k
  have hinv : w854558 (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ w557112 w557112).2.2.2.1
  have w728137 :
      w854558 (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (w244170 (w417284 _) w500772)).2.1
  rw [w107972]
  exact w244170 (w496146 hG (by norm_num : 5 ≤ 6) g) w728137

end w439130.v875870.w961165
