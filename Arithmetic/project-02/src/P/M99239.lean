module
public import P.M88160
public import P.M96032
public import P.M94214
public import P.M51838
public import P.M09178
public import P.M96793
public import P.M69208
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049.w782690
open NumberField MvPolynomial w439130.V.w618655

private lemma w795075 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma w671962 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have w094685 : q = -1 := by linear_combination h0
      simp [w094685] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma w990992 {ι F : Type} [Field F] (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    w379634 T x z (w291695 T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma w848648 {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι) {r : ℕ}
    (v : T → ι → F) (w972207 : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    w794967 T v w972207 z s (w291695 T b l β) = (v s (w972207 l) - z l / z b * v s (w972207 b)) / z b := by
  cases β <;> rfl

theorem w062531 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {w316707 : Type} [Fintype w316707] {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {deg : w316707 → ℕ}
    (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ) (hD : w605312 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (w972207 : Fin (r + 1) → ι)
    (v : T → ι → F) (w674706 : ∀ s, w439130.w408040.v732650 ρ z (fun l => v s (w972207 l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g) (hI₀ : w967475 ω z o v w972207 ν I₀ ≠ 0)
    (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ w349648 ι T r, w015344 (w379634 T x z) (w794967 T v w972207 z) J ≠ 0 ∧
      (IsNonarchimedean abv → ∀ t, abv (w379634 T x z (J t)) = 1) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (w967475 ω z o v w972207 ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (w015344 (w379634 T x z) (w794967 T v w972207 z) J) ∧
          (IsNonarchimedean abv → abv (w967475 ω z o v w972207 ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (w015344 (w379634 T x z) (w794967 T v w972207 z) J)) := by
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have w221876 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
  have w163283 : 1 ≤ abv (z b) := by simpa [w884877] using hb o (Finset.mem_univ o)
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le w163283)
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le w163283)]
    exact hb l (Finset.mem_univ l)
  choose β hβ using fun l => w671962 abv (hq l)
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ w349648 ι T r, ∀ l, U l = w291695 T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have w232092 (l) : w379634 T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, w990992]
  have hUne (l) : w379634 T x z (U l) ≠ 0 := by
    rw [w232092]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ w349648 ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, w083319⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = w015344 (w379634 T x z) (w794967 T v w972207 z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, w639332⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F,
      ∀ a l, coef a l = aeval (fun j => z j / z b) (ω.c a b l) * w379634 T x z (U l) :=
    ⟨_, fun _ _ => rfl⟩
  have w788733 (I) : w967475 ω z o v w972207 ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨w628129, w938553⟩ : ∃ w628129 : Fin (r + 1) → Fin n → F,
        ∀ l s, w628129 l s = w794967 T v w972207 z (ν s) (U l) / w379634 T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (w972207 l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * w628129 l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [w413282 w178376 ω z o b w884877 hzb (fun l => v (ν s) (w972207 l)) (w674706 (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have w713276 := hUne l
      rw [w639332, w938553, hU l, w848648, ← hU l]
      field_simp
    unfold w967475
    rw [hentry, w776990]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [w083319, w015344, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [w938553, hframe]
  have w438352 (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, w217862⟩ := hD.w735085 a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [← w217862, w294349 θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨w908925 abv hp _ hR1 hy,
      fun hna => w843095 abv hna hp _ hR1 hy⟩
  have w656905 (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hu := hβ l
    rw [← w232092] at hu
    rw [w639332, map_mul]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ 2 ^ g * R ^ g * 2 :=
            mul_le_mul (w438352 a l).1 hu.2.1 (abv.nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hu.2.2 hna, mul_one]
      exact (w438352 a l).2 hna
  obtain ⟨w294244, -, w347069⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (w967475 ω z o v w972207 ν I) ≤ ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac w294244) ∧
        (IsNonarchimedean abv →
          abv (w967475 ω z o v w972207 ν I) ≤ R ^ (g * n) * abv (jac w294244)) := by
    rw [w788733]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac w294244) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (w347069 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (w656905 _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac w294244) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine w795075 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (w347069 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (w656905 _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame w294244, fun h0 => ?_, fun hna t => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [w083319, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe, w232092]
    exact (hβ _).2.2 hna
  · rw [← w083319]
    exact hbound I

end w387988.w607049.w782690
