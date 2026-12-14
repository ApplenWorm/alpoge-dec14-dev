import P.M01500
import P.M49028
import P.M29261

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

private theorem w331559 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (w751433 z U V l)) = w751433 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem w968631 {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (w170455 ρ u m i)) = w170455 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [w170455, map_rename]
  · simp [w170455]

private theorem w217616 {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

theorem w323721 (hP : w066695) (hN : w674572) (w712974 : w878352) (w285604 : w455984)
    (hSt : w792571) (hK : w444034) : w195240 := by
  intro B hB F _ _ ι κ _ _ n s k J hι hκ hn hnk hs w513829
  intro z ρ u g τ γ M hz hρ hu hM w354958
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, w632629, w285666, hB', w394241, w847376⟩ := hN F B k J hk w513829
  have w816570 : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ w370835 (z (u j)) ≤ w370835 U ∧
      w168457 U ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧ w168457 V ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧
      w168457 m ≤ Real.log (9 * w281795 F ^ 2) ∧ w370835 m ≤ Real.log (9 * w281795 F ^ 2) :=
    fun j => hP F (z (u j)) (hu j j.2).2.1
  choose U V m w375108 using w816570
  have w966832 : k ≤ w368313 k := by unfold w368313; nlinarith
  have w055344 : 3 * k ≤ w368313 k := by unfold w368313; nlinarith
  have w179842 : Fintype.card (w203952 ι s) ≤ w368313 k := by
    simp only [w203952, Fintype.card_sum, Fintype.card_fin]
    omega
  have w826264 : Fintype.card (w464163 κ s) ≤ w368313 k := by
    simp only [w464163, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (w368313 k) ≤ w096240 B k := by
    unfold w096240 w368313
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have w240261 := w712974 F ι s J z u τ U V w632629 w847376 hz fun j => ⟨(w375108 j).2.2.2.2.1, (w375108 j).2.2.2.2.2.1⟩
  have w721173 := w285604 F ι κ s k (w096240 B k) (B (w368313 k)) J z ρ u U V m hk hQ w632629 hρ fun j =>
    ⟨(w375108 j).1, (mul_le_mul_of_nonneg_left (w375108 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', w643666⟩ := hSt F ι s k J z u g γ M U V m hk hs w632629 w394241
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM w354958
    fun j => ⟨(w375108 j).2.1, (w375108 j).2.2.1, (w375108 j).2.2.2.1, (w375108 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, w225853⟩ := hB F (w203952 ι s) (w464163 κ s) n s (w368313 k) (2 * J) w179842 w826264 hn
    (hnk.trans w966832) (hs.trans w966832) w285666 (w751433 z U V) (w170455 ρ u m) (w903972 u s) g (w418742 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) w240261 w721173 hst hM' w643666
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt w966832 hkp, ?_⟩
  rw [w331559, w968631] at w225853
  refine hK p ι κ n s k (w368313 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn w055344 ?_ (fun j hj => (hu j hj).1) w225853
  have w728137 : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact w217616 _ w728137

end w439130.w906888.w735106.v105787
