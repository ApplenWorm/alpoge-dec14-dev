import P.M51020
import P.M81379

noncomputable section
namespace w439130.v274497.w724930
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w966260.w930355

theorem w945582 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    w526300 (rename f P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem w294053 {σ : Type} (P Q : MvPolynomial σ ℤ) : w526300 (P - Q) ≤ w526300 P + w526300 Q := by
  rw [sub_eq_add_neg]
  exact (w187810 _ _).trans (by rw [w423254])

theorem w354196 {σ : Type} (n : σ) : v721114 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, w289370]
  norm_num

theorem w363123 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : v721114 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (w294053 _ _).trans ?_⟩
  rw [X, C_apply, w289370, w289370]
  norm_num
  omega

theorem w459499 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, v721114 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : v992012 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ w526300 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (w336911 Φ hΦ m _).1.trans (hm m hm'))
  · refine (w856059 _ _).trans ?_
    calc ∑ m ∈ P.support, w526300 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (w336911 Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : v963597 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem w301810 (l : Fin d) : v721114 2 1 (v724479 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [w071937]
    exact w354196 _
  · rw [w455121 𝓛 a ξ ⟨l, h⟩, w149666]
    exact w363123 _ (w799730 a l)

theorem w407109 (m : 𝓛.γ ⊕ Fin d) :
    v721114 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (v724479 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ w067722 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact w354196 _
  · have h := w301810 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, w945582 Sum.inr_injective]; exact h.2⟩

theorem w997164 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : v992012 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ w526300 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  w459499 _ (w407109 𝓛 a ξ) hP

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : v992012 b P) : v992012 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (w945582 hf P).trans_le hP.2⟩

theorem w022237 {g e : ℕ} (hg : 𝓛.v074912 g) (w135836 : e ≤ g) (hξ : ∀ i, v992012 e (ξ i)) (δ : v262029 𝓛 a ξ) :
    v992012 (2 * g + 1) (w215121 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := w997164 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [w215121, w149666, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (w294053 _ _).trans ?_⟩
    rw [X, w289370, w775602]
    omega
  · have h := w997164 𝓛 a ξ (w903527 Sum.inr_injective (hξ z.1))
    rw [w215121, w149666, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (w294053 _ _).trans ?_⟩
    rw [X, w289370]
    have := (h.2.trans (h2 e w135836))
    simp only [Int.natAbs_one]
    omega

theorem w661206 {g e : ℕ} (hg : 𝓛.v074912 g) (w135836 : e ≤ g) (hξ : ∀ i, v992012 e (ξ i)) :
    (w213036 𝓛 a ξ).v074912 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [w213036], by simp [w213036]⟩,
    fun j => w022237 𝓛 a ξ hg w135836 hξ (v842903 𝓛 a ξ j)⟩

theorem w463871 {e : ℕ} (he : 0 < e) (hξ : ∀ i, v992012 e (ξ i)) (l : w067722 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, v992012 e P ∧ v779970 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [v779970]⟩
    have := (w354196 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [v779970, Sum.elim_inr]
    rcases v842903 𝓛 a ξ j with u | _ | z
    · have hs := w363123 u.1 (t := -shift a u.1) (by simpa using w799730 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [w540482]
    · exact ⟨1, ⟨by simp, by rw [← w526300, w775602]; exact Nat.one_le_two_pow⟩, by simp [w540482]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end w439130.v274497.w724930
