import P.M12865
import P.M52092

namespace w595962

open w242173.K w217432 w357067.w664428

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open w561525 in
theorem w071528 (h : w421579 Ω) {b b' : w529675 (Fin g) M} {l} (e : v749107 b' = -v749107 b + w502884 l) :
    w439130.w611278.w667951 M Ω b' = ex (-2 * ((v749107 b).1 ⬝ᵥ (w502884 l).2) : ℝ) * w439130.w611278.w667951 M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (w502884 l).1 ⬝ᵥ (w502884 l).2 := by simp [w502884, dotProduct]
  rw [w360781 h.1, w360781 h.1, w855666, w855666, e, w458608 h,
    w932225, ← w158689, w256371, w256371, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← w958366, ← w958366, ← w958366,
    w001669 (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (w502884 l).2 (v749107 b).1]
  push_cast
  ring

theorem w003108 {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : w529675 (Fin g) 2) :
    ∃ b : w529675 (Fin g) (4 * m), v749107 b = (Pi.single o (1 / 4), fun _ => 1 / 4) + v749107 t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [v749107, hj] <;> field_simp <;> ring
  · simp [v749107]; field_simp; ring

open w561525 in
theorem w147097 (g₀ : g ≠ 0) (h : w421579 Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : w439130.w611278.w046480 i (w439130.w611278.w667951 M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (w971493 h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := w003108 m₀ o t
  obtain ⟨b', hb'⟩ := w003108 m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := w071528 h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [v749107, w502884, hj, rev, -Fin.val_rev] <;> ring
      · simp [v749107, w502884, rev, -Fin.val_rev]; ring)
  have n : w439130.w611278.w667951 (4 * m) Ω b ≠ 0 := by
    rw [w791820 h, v159054, ← hb] at ht
    rw [w360781 h.1]
    exact mul_ne_zero (w714227 _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← w958366, ← zpow_one (-1 : ℂ), ← w158689, w001669 (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (v749107 b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [v749107, dotProduct, Finset.sum_div]
    simp only [w502884, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem w345432 (g₀ : g ≠ 0) {K : w870640} [NumberField K] {A : w589644 K} {e : w340002 →+* ℂ} {j : V (Fin g) →+ w632472 A e}
    (t : w062698 A Ω j) (principal : ∀ l, j (w502884 l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → w391106 A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := w917216 t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, w892023.J.w672824.v817048 hσ⟩ (j a) = j a :=
    (v790910.w300491.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := w880104 ga ⟨σ, w892023.J.w672824.v817048 hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • w502884 l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • w502884 (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • w502884 (0, Pi.single o 1)) = 1 / 65536 := by
    rw [w561525.w370283, w561525.w542873, w561525.w319795]
    simp
    norm_num
  rw [w239205.T.w521204.w582664, LinearMap.mk₂_apply, s, ← w381542, ← w381542] at k
  convert k using 2 <;> push_cast <;> norm_num

end w595962
