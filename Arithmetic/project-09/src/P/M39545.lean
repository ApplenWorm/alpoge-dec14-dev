import P.M69094
import P.M36746

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module
open w408040.w064542 (w352313 w153806 w185053 w515586 w722391)

namespace w489106

theorem w305863 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : w681076 v (C c * p) = v c * w681076 v p := by
  classical
  unfold w681076
  rw [C_mul', support_smul_eq hc, Finset.mul_sum]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem w761801 {K σ : Type} [Field K] (v : AbsoluteValue K ℝ) {c : K} (hc : c ≠ 0)
    (p : MvPolynomial σ K) : w021005 v (C c * p) = v c * w021005 v p := by
  classical
  unfold w021005
  rw [C_mul', support_smul_eq hc, Real.mul_iSup_of_nonneg (v.nonneg c)]
  simp only [coeff_smul, smul_eq_mul, map_mul]

theorem w848054 {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) {c B : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, f i * c ≤ B) : (∏ i ∈ s, f i) * c ^ s.card ≤ B ^ s.card := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hf i) hc) fun i _ => h i

theorem w249533 {K : Type} [Field K] {q a N₀ : ℕ} {α π : Type} (f : MvPolynomial (Fin q) K → ℝ)
    (hf : ∀ p, 0 ≤ f p) (hmul : ∀ (β : Type) (s : Finset β) (g : β → MvPolynomial (Fin q) K),
      f (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f (g i))
    (ω : α → MvPolynomial (Fin q) K) (l : π → MvPolynomial (Fin q) K) (A : Fin a → α) (B : Fin N₀ → π)
    {c w352373 w865836 : ℝ} (hc : 0 ≤ c) (hω : ∀ i, f (ω i) * c ≤ w352373) (hl : ∀ p, f (l p) ≤ w865836) :
    f (w408040.w064542.w153806 ω l A B) * c ^ a ≤ w352373 ^ a * w865836 ^ N₀ := by
  have h2 := hmul Bool Finset.univ fun t => if t then ∏ i, ω (A i) else ∏ j, l (B j)
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false] at h2
  have hA := w848054 Finset.univ (fun i => f (ω (A i))) (fun i => hf _) hc fun i => hω (A i)
  have hB : ∏ j, f (l (B j)) ≤ w865836 ^ N₀ := by
    calc ∏ j, f (l (B j)) ≤ ∏ _j : Fin N₀, w865836 :=
          Finset.prod_le_prod₀ (fun j _ => hf _) fun j _ => hl (B j)
      _ = w865836 ^ N₀ := by simp
  simp only [Finset.card_univ, Fintype.card_fin] at hA
  have h1 := hmul (Fin a) Finset.univ fun i => ω (A i)
  have h3 := hmul (Fin N₀) Finset.univ fun j => l (B j)
  have hP1 : 0 ≤ ∏ i, f (ω (A i)) := Finset.prod_nonneg fun i _ => hf _
  have w489826 : 0 ≤ w352373 ^ a := le_trans (mul_nonneg hP1 (pow_nonneg hc a)) hA
  unfold w408040.w064542.w153806
  calc f ((∏ i, ω (A i)) * ∏ j, l (B j)) * c ^ a
      ≤ (f (∏ i, ω (A i)) * f (∏ j, l (B j))) * c ^ a :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg hc a)
    _ = (f (∏ i, ω (A i)) * c ^ a) * f (∏ j, l (B j)) := by ring
    _ ≤ ((∏ i, f (ω (A i))) * c ^ a) * (∏ j, f (l (B j))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 (pow_nonneg hc a)) h3 (hf _)
          (mul_nonneg hP1 (pow_nonneg hc a))
    _ ≤ w352373 ^ a * w865836 ^ N₀ := mul_le_mul hA hB (Finset.prod_nonneg fun j _ => hf _) w489826

theorem v279246 {V V'' D M Z B : ℝ} (q e N R : ℕ) (hV : 0 ≤ V) (w023400 : 0 ≤ V'') (w646646 : 0 ≤ M)
    (w512847 : 0 ≤ Z)
    (w462571 : V'' ^ q = D ^ (N * R) * V ^ q) (w032197 : Z ^ (q + 1) ≤ D * M) (hB : V'' * Z ^ (e * R) ≤ B ^ R) :
    V ^ q * Z ^ (q * e * R + N * R * (q + 1)) ≤ B ^ (R * q) * M ^ (N * R) := by
  have hB' : V'' ^ q * Z ^ (q * e * R) ≤ B ^ (R * q) := by
    calc V'' ^ q * Z ^ (q * e * R) = (V'' * Z ^ (e * R)) ^ q := by rw [mul_pow, ← pow_mul]; ring_nf
      _ ≤ (B ^ R) ^ q := pow_le_pow_left₀ (mul_nonneg w023400 (pow_nonneg w512847 _)) hB q
      _ = B ^ (R * q) := by rw [pow_mul]
  have hM : (Z ^ (q + 1)) ^ (N * R) ≤ (D * M) ^ (N * R) := pow_le_pow_left₀ (pow_nonneg w512847 _) w032197 _
  calc V ^ q * Z ^ (q * e * R + N * R * (q + 1))
      = V ^ q * Z ^ (q * e * R) * (Z ^ (q + 1)) ^ (N * R) := by rw [← pow_mul, pow_add]; ring_nf
    _ ≤ V ^ q * Z ^ (q * e * R) * (D * M) ^ (N * R) := mul_le_mul_of_nonneg_left hM (mul_nonneg (pow_nonneg hV _) (pow_nonneg w512847 _))
    _ = V'' ^ q * Z ^ (q * e * R) * M ^ (N * R) := by rw [w462571, mul_pow]; ring
    _ ≤ B ^ (R * q) * M ^ (N * R) := mul_le_mul_of_nonneg_right hB' (pow_nonneg w646646 _)

end w489106

theorem w115278 : w489106 := by
  intro w725063 w494214 w714391 w729143 w755378 w690977 w222112 w350212 w673793 w598609 w912555 w876472 F ι τ _ _ _ v n Λ ρ s z q y b₀ a N₀ w996693 hq hτ hm hW hΛ w963317 htan hind hb₀
  classical
  intro Δ R N S M Z
  have : Nonempty τ := ⟨b₀⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => v (z l)) ⟨b₀, Finset.mem_univ _⟩
  have hmax : ∀ l, v (z l) ≤ v (z b) := fun l => hb l (Finset.mem_univ _)
  have w512847 : Z = v (z b) := le_antisymm (ciSup_le hmax) (le_ciSup (f := fun l => v (z l)) (Finite.bddAbove_range _) b)
  have w214720 : 0 < v (z b) := lt_of_lt_of_le (v.pos hb₀) (hmax b₀)
  have hzb : z b ≠ 0 := fun h => by simp [h] at w214720
  have hμ : ∀ l, (fun l => if l ∈ Λ then z l else z b) l ≠ 0 := fun l => by
    simp only []; split_ifs with h
    exacts [hΛ l h, hzb]
  have w611074 : (fun l => if l ∈ Λ then z l else z b) b = z b := by simp only []; split_ifs <;> rfl
  obtain ⟨G, c, w740289, w557112⟩ := w755378 F v τ q z y _ b hind hμ w611074
  have w646646 : 0 ≤ M := Real.iSup_nonneg fun _ => v.nonneg _
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ⨆ I : Fin (q + 1) → τ,
      v (w408040.w078202 z y I) / ∏ t, v (if I t ∈ Λ then z (I t) else z b) := ⟨_, rfl⟩
  rw [← hP] at w557112
  have w032197 : Z ^ (q + 1) ≤ v G.det * M := by
    have hsup : P * Z ^ (q + 1) ≤ M := by
      rw [hP, Real.iSup_mul_of_nonneg (pow_nonneg (w512847 ▸ w214720.le) _)]
      exact ciSup_le fun I => w512847 ▸ w690977 F v τ Λ z q y b hmax hΛ I
    calc Z ^ (q + 1) = 1 * Z ^ (q + 1) := (one_mul _).symm
      _ ≤ (v G.det * P) * Z ^ (q + 1) := mul_le_mul_of_nonneg_right w557112 (pow_nonneg (w512847 ▸ w214720.le) _)
      _ = v G.det * (P * Z ^ (q + 1)) := mul_assoc _ _ _
      _ ≤ v G.det * M := mul_le_mul_of_nonneg_left hsup (v.nonneg _)
  obtain ⟨y'', w417329⟩ : ∃ y'' : Fin q → τ → F, y'' = fun j => ∑ k, G j k • y k + c j • z := ⟨_, rfl⟩
  have w387345 : ∀ j l, v (y'' j l) ≤ v (if l ∈ Λ then z l else z b) := fun j l => by
    have h := w740289 j l
    subst w417329
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have w066275 : ∀ j l, v (y'' j l) ≤ v (z b) := fun j l =>
    (w387345 j l).trans (by split_ifs; exacts [hmax l, le_rfl])
  obtain ⟨w829183, w033420⟩ := w714391 F ι τ Λ ρ s z q y G c b₀ w963317 htan
  have w453259 := (w714391 F ι τ Λ ρ s z q y G c b w963317 htan).1
  rw [← w417329] at w829183 w033420 w453259
  have w066773 : ∀ i, C (z b) ^ (s.W + s.k) * w563317 s z y'' b₀ i =
      C (z b₀) ^ (s.W + s.k) * w563317 s z y'' b i := by
    intro i
    have h := congrArg (w408040.w064542.subst G.transpose) (w729143 F ι τ Λ ρ s z q y w963317 htan b₀ b i)
    rw [w829183 i, w453259 i]
    simpa only [w408040.w064542.subst, map_mul, map_pow, aeval_C, algebraMap_eq] using h
  have w051239 : Z = v (z b) := w512847
  have w019127 : 0 ≤ Z := w512847 ▸ w214720.le
  have w269974 : ∀ (f : MvPolynomial (Fin q) F → ℝ), (∀ {x : F} (p : MvPolynomial (Fin q) F), x ≠ 0 →
      f (C x * p) = v x * f p) → ∀ i, v (z b) ^ (s.W + s.k) * f (w563317 s z y'' b₀ i) =
        v (z b₀) ^ (s.W + s.k) * f (w563317 s z y'' b i) := by
    intro f hf i
    have h := congrArg f (w066773 i)
    rwa [← map_pow, ← map_pow, hf _ (pow_ne_zero _ hzb), hf _ (pow_ne_zero _ hb₀), map_pow, map_pow] at h
  have w651705 : ∀ {x y' B : ℝ}, v (z b) ^ (s.W + s.k) * x = v (z b₀) ^ (s.W + s.k) * y' →
      y' ≤ B * v (z b) ^ s.W → x * Z ^ s.k ≤ B * v (z b₀) ^ (s.W + s.k) := by
    intro x y' B h1 h2
    rw [w051239]
    refine le_of_mul_le_mul_left ?_ (pow_pos w214720 s.W)
    calc v (z b) ^ s.W * (x * v (z b) ^ s.k) = v (z b) ^ (s.W + s.k) * x := by ring
      _ = v (z b₀) ^ (s.W + s.k) * y' := h1
      _ ≤ v (z b₀) ^ (s.W + s.k) * (B * v (z b) ^ s.W) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (v.nonneg _) _)
      _ = v (z b) ^ s.W * (B * v (z b₀) ^ (s.W + s.k)) := by ring
  have w034748 : ∀ i, w681076 v (w563317 s z y'' b₀ i) * Z ^ s.k ≤
      ((2 * n + 1) ^ (2 * n) * q ^ s.m * S) * v (z b₀) ^ (s.W + s.k) := fun i =>
    w651705 (w269974 (w681076 v) (fun p hx => w489106.w305863 v hx p) i)
      (w912555 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ w387345).1
  have w361282 : IsNonarchimedean v → ∀ i, w021005 v (w563317 s z y'' b₀ i) * Z ^ s.k ≤
      S * v (z b₀) ^ (s.W + s.k) := fun hna i =>
    w651705 (w269974 (w021005 v) (fun p hx => w489106.w761801 v hx p) i)
      ((w912555 F v n τ Λ s z q y'' b b i hτ hm hW hmax hΛ w387345).2 hna)
  have w604852 : ∀ p, w681076 v (w352313 z y'' p) ≤ 2 * q * Z ^ 2 := fun p =>
    w051239 ▸ (w876472 F v τ q z y'' b hmax w066275 p).1
  have w032092 : IsNonarchimedean v → ∀ p, w021005 v (w352313 z y'' p) ≤ Z ^ 2 := fun hna p =>
    w051239 ▸ (w876472 F v τ q z y'' b hmax w066275 p).2 hna
  have w981713 : ∀ k, (w153806 (w563317 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2).IsHomogeneous N :=
    fun k => w515586 _ _ (w725063 F τ Λ s z q y b₀) (w494214 F τ q z y).1 _ _
  have he'' : (fun k => w153806 (w563317 s z y'' b₀) (w352313 z y'') (w996693 k).1 (w996693 k).2) =
      fun k => w408040.w064542.subst G.transpose
        (w153806 (w563317 s z y b₀) (w352313 z y) (w996693 k).1 (w996693 k).2) := by
    funext k
    rw [← w722391]
    congr 1
    · funext x; exact w829183 x
    · funext x; exact w033420 x
  obtain ⟨hrank, hconj⟩ := w222112 F q N
  have hV : v (w996708 fun k => w153806 (w563317 s z y'' b₀) (w352313 z y'') (w996693 k).1 (w996693 k).2).det ^ q =
      v G.det ^ (N * R) * v Δ ^ q := by
    rw [he'', hconj _ _ w981713, map_mul, mul_pow, ← map_pow, w350212 F q N G.transpose, hrank,
      Matrix.det_transpose, map_pow]
  have hcard : (Finset.univ : Finset (w420116 q N)).card = R := Finset.card_univ
  have hbound : ∀ (f : MvPolynomial (Fin q) F → ℝ) (w352373 w865836 : ℝ), (∀ p, 0 ≤ f p) →
      (∀ (β : Type) (t : Finset β) (g : β → MvPolynomial (Fin q) F), f (∏ i ∈ t, g i) ≤ ∏ i ∈ t, f (g i)) →
      v (w996708 fun k => w153806 (w563317 s z y'' b₀) (w352313 z y'') (w996693 k).1 (w996693 k).2).det ≤
        ∏ k, f (w153806 (w563317 s z y'' b₀) (w352313 z y'') (w996693 k).1 (w996693 k).2) →
      (∀ i, f (w563317 s z y'' b₀ i) * Z ^ s.k ≤ w352373) → (∀ p, f (w352313 z y'' p) ≤ w865836) →
      v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤ (w352373 ^ a * w865836 ^ N₀) ^ (R * q) * M ^ (N * R) := by
    intro f w352373 w865836 w029106 hmul w140326 hω hl
    have hfac := fun k => w489106.w249533 f w029106 hmul (w563317 s z y'' b₀) (w352313 z y'')
      (w996693 k).1 (w996693 k).2 (pow_nonneg w019127 s.k) hω hl
    have w264725 := w489106.w848054 Finset.univ _ (fun k => w029106 _)
      (pow_nonneg (pow_nonneg w019127 s.k) a) hfac
    rw [hcard] at w264725
    have hB : v (w996708 fun k => w153806 (w563317 s z y'' b₀) (w352313 z y'') (w996693 k).1 (w996693 k).2).det *
        Z ^ (s.k * a * R) ≤ (w352373 ^ a * w865836 ^ N₀) ^ R := by
      rw [pow_mul, pow_mul]
      exact (mul_le_mul_of_nonneg_right w140326 (pow_nonneg (pow_nonneg (pow_nonneg w019127 _) _) _)).trans w264725
    rw [show q * a * R * s.k + N * R * (q + 1) = q * (s.k * a) * R + N * R * (q + 1) by ring]
    exact w489106.v279246 q (s.k * a) N R (v.nonneg _) (v.nonneg _) w646646 w019127 hV w032197 hB
  have w022392 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ w681076 v p := fun p =>
    Finset.sum_nonneg fun _ _ => v.nonneg _
  have w443210 : ∀ p : MvPolynomial (Fin q) F, 0 ≤ w021005 v p := fun p => Real.iSup_nonneg fun _ => v.nonneg _
  refine ⟨(hbound (w681076 v) _ _ w022392 (fun β t g => (w598609 F v (Fin q) β t g).1) (w673793 F v q N _).1
      w034748 w604852).trans (le_of_eq ?_), fun hna => (hbound (w021005 v) _ _ w443210
      (fun β t g => (w598609 F v (Fin q) β t g).2 hna) ((w673793 F v q N _).2 hna) (w361282 hna) (w032092 hna)).trans
      (le_of_eq ?_)⟩
  · push_cast
    ring
  · ring
