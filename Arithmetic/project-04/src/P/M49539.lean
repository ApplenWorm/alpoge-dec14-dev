import P.M87475

noncomputable section

namespace w439130.w494928

open MvPolynomial NumberField Module Height V V.w618655 v518328 w772194 w705092.Cone w705092.w374723

namespace w268796

def v688623 {M : ℕ} (X : w379801 M) : w705092.Cone.w523590 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := X.dual
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem w804391 {M : ℕ} (X : w379801 M) : X.n ≤ M + 1 := by
  have h : Function.Injective (X.x ∘ X.T) := X.basis.1.injective
  simpa using Fintype.card_le_of_injective _ h.of_comp

theorem w660243 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (w660243 hG _)

theorem v049081 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : G g ^ (2 * g + 2) ≤ G^[99] g := by
  have h0 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h1 : 2 * g ≤ G g := by
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h2 : G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : G^[2] g ≤ G^[99] g := by
    rw [show 99 = 2 + 97 from rfl, Function.iterate_add_apply]
    exact (hG.1.iterate 2) (w016201 hG 97 g)
  calc G g ^ (2 * g + 2) ≤ (G g + 2) ^ (G g + 2) := h2
    _ ≤ G (G g) := hG.2 _
    _ = G^[2] g := rfl
    _ ≤ G^[99] g := h3

end w268796

theorem w268796 : w138651 := by
  intro hP hD G G' hL hC g M r B e X w196031 hS hB
  obtain ⟨c, hc, hcs⟩ := hC g M r B e X w196031 hS hB
  obtain ⟨a, ha⟩ := hP X.n (w268796.v688623 X)
  refine ⟨a, fun m i t f hf w114966 => ?_⟩
  have hG := hL.1
  have hN1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g)
  have hd : c ^ (m + i) ≠ 0 := pow_ne_zero _ hc
  have hli : LinearIndependent ℚ (fun l => c ^ (m + i) * f l) :=
    hf.map' (LinearMap.mulLeft ℚ (c ^ (m + i)))
      (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hd))
  have h1 := ha (G g * (m + i)) t (fun l => c ^ (m + i) * f l) hli
    (fun l => hcs m i (f l) (w114966 l))
  have h2 := hD g M X hS
  have hM : M + 1 ≤ g + 1 := by have := w196031.1; omega
  have hn : X.n ≤ g + 1 := (w268796.w804391 X).trans hM
  have w469849 : g ≤ G g := w268796.w660243 hG g
  have h3 : G g * (m + i) + a ≤ G g * (m + i + a) := by nlinarith
  have h4 : g ^ (M + 1) ≤ G g ^ (g + 1) :=
    (Nat.pow_le_pow_left w469849 _).trans (Nat.pow_le_pow_right hN1 hM)
  have h5 : G g ^ X.n ≤ G g ^ (g + 1) := Nat.pow_le_pow_right hN1 hn
  have w911673 : G g ^ (g + 1) * G g ^ (g + 1) ≤ G' g := by
    rw [← pow_add, show g + 1 + (g + 1) = 2 * g + 2 by ring]
    exact (w268796.v049081 hG g).trans (hL.2 g)
  calc t ≤ _ := h1
    _ ≤ g ^ (M + 1) * (G g * (m + i + a)) ^ X.n :=
        Nat.mul_le_mul h2 (Nat.pow_le_pow_left h3 _)
    _ = g ^ (M + 1) * G g ^ X.n * (m + i + a) ^ X.n := by rw [mul_pow, mul_assoc]
    _ ≤ G g ^ (g + 1) * G g ^ (g + 1) * (m + i + a) ^ X.n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul h4 h5)
    _ ≤ G' g * (m + i + a) ^ X.n := Nat.mul_le_mul_right _ w911673

end w439130.w494928
