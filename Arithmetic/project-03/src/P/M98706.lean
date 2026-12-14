module
public import P.M24314
public import P.M02096
public import P.M49081
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 Fintype Matrix
open scoped Nat

namespace w030316

def w452908 {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem w718619 (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (w452908 F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, w452908,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem w425605 (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (w452908 F H D).map f = w452908 (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [w452908, apply_ite f]

end w030316

open w030316 in
theorem w322199 : w011293 := by
  intro G G' hGG' w745081 hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have w864562 : w767388 G := hGG'.1
  have w417285 : v129817 G := w745081.2.2.1
  obtain ⟨h, hh, w123637⟩ := hrel E g ι w hw
  have w573381 : E.w889322 (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, w586498 (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, w586498 (by omega) hPb, hPz⟩
  obtain ⟨F, hF, w752645⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) w573381
  obtain ⟨e, c, d, hq⟩ := w809853 w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) w752645 w123637 hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := w864562.v707039 (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have w304552 : G (2 * g) ≤ G^[2] g := w864562.v073861 h2g
  have hgm : 2 * g < G (2 * g) := w864562.v269580 _
  have w867791 : G g ≤ G (2 * g) := w864562.1 (by omega)
  have w324516 : 3 ≤ G^[2] g := le_trans (by norm_num) (w864562.w397981 g)
  have w313177 : 5 ≤ G^[3] g := w864562.up (le_trans (by norm_num) (w864562.w397981 g)) (by norm_num)
  have w078760 : G (2 * g) ^ 3 ≤ G^[3] g := w864562.v049081 w304552 w324516
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := w864562.v904578 w313177 w078760
  have w534712 : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := w864562.v073861 hsize
  have w155656 : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ w155656
  have w855649 : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := w452908 F H fun t j => pderiv (Sum.inl t) (F j)
  have w740289 : v721114 (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ w867791
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact w586498 (by omega) (w248387 (w954167 (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact w586498 (g := G (2 * g) + G (2 * g)) (by omega) (w248387 (hF l).2 (hF k).2)
        · exact w231464 _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact w586498 (g := G g) (by omega) (w903527 _ (hh i).2)
        · exact w231464 _
  have hb : ∀ j, v992012 (5 * G (2 * g) ^ 3) (F j) := fun j => w586498 w855649 (hF j).2
  have hex : ∃ x, A.map (w110843 ℚ) *ᵥ x = w110843 ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [w425605, w718619, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, w681601, w473756, -, hx⟩ := w417285 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F w740289 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial w681601 ((w473756.trans w534712).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le w304552 (by norm_num))).trans hdvd
  refine w120608 w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) w752645 (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [w718619, Pi.smul_apply] at this
  exact this.symm

end w439130.w364882
