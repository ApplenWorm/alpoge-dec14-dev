import P.M12966
import P.M31482

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144 w800262)
open w439130.w078010.w485582

namespace w024490

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {η S : Type} [CommRing S] [Algebra K S]

theorem w434571 {ι : Type} [Fintype ι] (hL : w800262) (w : η → WittVector p S) {c : ℕ}
    {f : ι → WittVector p S} (h : ∀ i, w575651 p m K w c (f i)) :
    w575651 p m K w (Fintype.card ι * c) (∏ i, f i) := by
  choose hf f' hff' hf' using h
  have e : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  refine ⟨?_, ∏ i, f' i, ?_, ?_⟩
  · rw [← e]
    exact w216139 hL w Finset.univ fun i _ => hf i
  · rw [← Finset.prod_mul_distrib]
    simp [hff']
  · rw [← e]
    exact w216139 hL w Finset.univ fun i _ => hf' i

theorem w911949 {N : ℕ} (hL : w800262) (w : η → WittVector p S) {c : ℕ}
    (a : Matrix (Fin N) (Fin N) (WittVector p S)) (ht : a.BlockTriangular id)
    (h : ∀ i k, w130144 p K (m + 1) w c (a i k)) (hd : ∀ i, w575651 p m K w c (a i i)) :
    ∃ M : Matrix (Fin N) (Fin N) (WittVector p S), a * M = 1 ∧ M.BlockTriangular id ∧
      ∀ i k, w130144 p K (m + 1) w (N * c + N * c : ℕ) (M i k) := by
  have w557112 : w575651 p m K w (N * c) a.det := by
    rw [Matrix.det_of_isUpperTriangular (M := a) ht]
    have hp := w434571 hL w hd
    rwa [Fintype.card_fin] at hp
  obtain ⟨M, haM, -, hM⟩ := w145138 hL w a h w557112
  have : Invertible a := invertibleOfRightInverse a M haM
  refine ⟨M, haM, ?_, fun i k => ?_⟩
  · rw [← Matrix.inv_eq_right_inv haM]
    exact Matrix.blockTriangular_inv_of_blockTriangular ht
  · have hk := hM i k
    rwa [Fintype.card_fin] at hk

theorem v498324 {s r g θ' k : ℕ} (hg : s + r ≤ g) (hk : θ' + 1 ≤ k) :
    ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) ≤ (g + k + 2) ^ 5 := by
  have h1 : s + r ≤ g + k + 2 := by omega
  have h2 : g + g * g ≤ (g + k + 2) * (g + k + 2) := by nlinarith
  have h3 : θ' + 1 ≤ g + k + 2 := by omega
  have h4 : 2 ≤ g + k + 2 := by omega
  calc ((s + r) * (g + g * g) + (s + r) * (g + g * g)) * (θ' + 1) = 2 * (s + r) * (g + g * g) * (θ' + 1) := by ring
    _ ≤ (g + k + 2) * (g + k + 2) * ((g + k + 2) * (g + k + 2)) * (g + k + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h1) h2) h3
    _ = (g + k + 2) ^ 5 := by ring

end w024490

open w024490 in
theorem w906637 : w024490 := by
  intro hL lin w249014 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f hC hΓ hk _ hB I hI w795580
  obtain ⟨-, -, -, -, hσ, -⟩ := hC.w849280
  obtain ⟨-, huv, hU⟩ := hC.units
  obtain ⟨-, -, hE⟩ := hC.elements
  obtain ⟨-, w604799⟩ := hC.w117456
  obtain ⟨-, -, w316654⟩ := w604799 f
  obtain ⟨-, w579418, hfr, -⟩ := w316654 j
  obtain ⟨⟨-, u', huu', -⟩, ⟨w573381, v', hvv', hv'⟩⟩ := huv (P.shape f).real
  have w004956 : w575651 p m K w g v' := ⟨hv', _, by rw [mul_comm]; exact hvv', w573381⟩
  have hu : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 :=
    Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ huu')
  obtain ⟨a, ha⟩ : ∃ a : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S),
      ∀ i k, a i k = z.b j f (i, k) * v' ^ P.σ j k := ⟨fun i k => _, fun _ _ => rfl⟩
  have hb : ∀ q, w130144 p K (m + 1) w g (z.b j f q) := fun q => hE (some j) f (Sum.inr (some q))
  have w477261 : ∀ i k, w130144 p K (m + 1) w (g + g * g : ℕ) (a i k) := fun i k => by
    rw [ha]
    exact w796526 hL w (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 k)) g)
      (w385127 hL w (hb (i, k)) (w718207 hL w hv' (P.σ j k)))
  have hdiag : ∀ i, w575651 p m K w (g + g * g) (a i i) := fun i => by
    rw [ha]
    exact w073620 hL w (Nat.add_le_add_left (Nat.mul_le_mul_right g ((hσ j).2 i)) g)
      (w462210 hL w ((hU j).2 f i) (w629310 hL w w004956 (P.σ j i)))
  have w631905 : a.BlockTriangular id := fun i k hki => by
    rw [ha, w579418 (i, k) hki, zero_mul]
  obtain ⟨M, haM, w245137, hM⟩ := w911949 hL w a w631905 w477261 hdiag
  have w333519 : ∀ n : ℕ, z.v (P.shape f).real ^ n * v' ^ n = 1 := fun n => by rw [← mul_pow, hvv', one_pow]
  have hcol : P.w046266 z j = P.w667821 z j f * a := by
    refine Matrix.ext fun l k => ?_
    simp only [w308973.w046266, w308973.w667821, Matrix.mul_apply, ha]
    calc z.x l * P.v761929 z j l k = z.x l * Ring.inverse (z.u (P.shape f).real) * v' ^ P.σ j k *
          (z.u (P.shape f).real * z.v (P.shape f).real ^ P.σ j k * P.v761929 z j l k) := by
          linear_combination (-(z.x l * P.v761929 z j l k * (z.v (P.shape f).real ^ P.σ j k * v' ^ P.σ j k))) * hu -
            z.x l * P.v761929 z j l k * w333519 (P.σ j k)
      _ = _ := by
          rw [hfr l k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          linear_combination (z.x l * v' ^ P.σ j k * z.b j f (i, k) * z.y j f (some l, i)) * hu
  have w003287 : P.w667821 z j f = P.w046266 z j * M := by rw [hcol, Matrix.mul_assoc, haM, Matrix.mul_one]
  have hA : (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j)ᶜ =
      Finset.univ.filter fun i : Fin (s + r) => (j : ℕ) ≤ i := by
    ext i
    simp [not_lt]
  have key := w249014 hL lin p m Γ (θ' + 1) ((s + r) * (g + g * g) + (s + r) * (g + g * g))
    ((s + r - j) * T * p ^ m - P.y j * p ^ m) K S _ _ η Q z.x (P.w046266 z j) M
    (Finset.univ.filter fun i : Fin (s + r) => (i : ℕ) < j) w 𝔅 hΓ hM
    (fun i k hi hk => w245137 (show k < i by simp at hi hk; exact Fin.lt_def.2 (by omega)))
    (fun I hI hd => hB I hI (by rw [hA] at hd; exact Nat.lt_sub_iff_add_lt.1 hd))
    I hI (by rw [hA]; exact Nat.lt_sub_iff_add_lt.2 w795580)
  rw [w003287]
  have hsize := hC.size
  have hpos : 0 < (g + 1) ^ 3 := by positivity
  refine mul_le_mul' le_rfl (w251555 hL w ?_) key
  exact_mod_cast v498324 (s := s) (r := r) (by omega) (by omega)

end w439130.w078010
