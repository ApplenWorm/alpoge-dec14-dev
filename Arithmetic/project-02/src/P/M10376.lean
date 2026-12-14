import P.M53953
import P.M35996
import P.M88644
import P.M76217
import P.M96831

noncomputable section

namespace w439130.v917244

open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750
open w439130.v262029.w374723.w374404 (v767216 v939105 v082918)
open w439130.v262029.w374723.Field.v155653.w206751 (w958761 w556165)

namespace w251550

theorem w586498 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, w586498 h hb, he⟩

theorem w968506 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : w854558 e y x) : w854558 e' y x :=
  w211533 h hx

theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y 0 :=
  ⟨X none, X_ne_zero _, (w951798 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem v122144 {K F : Type} [Field K] [Field F] (z : v294081 K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← v939105 z hf hi, mul_inv_cancel₀ h0, w439130.v262029.w374723.w374404.v511997]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem w936188 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem w268920 {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem w326537 (dual : w850248.w248227) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (w573381 : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) w573381.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, w573381.injective.eq_iff]

theorem w310892 (ext : w850248.w469660) (E : w198150) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, w268920]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, w268920]
    simp [hD]

theorem v022012 {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.v073861 hx) (by omega)

end w251550

open w251550 in
theorem w447679 : w654164 := by
  intro dual ext G G' hL w727006 cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨w496484, w129731, dependent, -, -, -, -, deriv, -⟩ := w727006
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have w817848 : ∀ {f : E.K} {e : ℕ}, w854558 e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (w968506 he hf)
  have w333658 := w568469 E.y
  have h12 : G 1 ≤ G^[2] g := hG.v073861 (i := 1) (Nat.one_le_of_lt (hG.v269580 g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → w854558 (G^[2] g) E.y (m : E.K) :=
    fun m hm => w968506 h12 ((w496484 E 1 0 0 w333658 w333658).2.2.2.2.2 m hm)
  have h1 : w854558 (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : w854558 (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.w016201 2 g
  have w215061 : ∀ a, E.w889322 (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have w252782 : ∀ a l, w854558 (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (w215061 a) (w968506 hg2 (hx l))
  have w509033 : ∀ a l, D a (x l) ∈ z.A := fun a l => w817848 (w252782 a l) (v022012 hL (k := 2) (by norm_num) le_rfl)
  have w407272 : ∀ l, x l ∈ z.A := fun l => w817848 (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have w561228 : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    w817848 (w496484 E g _ _ (hx l) (hx l)).2.2.2.1 (v022012 hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨w407272 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, v767216]
    · rw [div_eq_mul_inv, v939105 z (w509033 a l) (w561228 l), (v122144 z (w407272 l) (w561228 l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra w713276
      have hm := w958761 z x (z.val ∘ x) hxA p
      have w240261 : w854558 (G g) E.y (aeval x p) :=
        (w129731 E g ι).1 x _ hx ⟨p, 1, hp, w002415 g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        w817848 (w496484 E (G g) _ _ w240261 w240261).2.2.2.1 (v022012 hL (k := 1) (by norm_num) le_rfl)
      exact (v122144 z hm.1 hi w713276).2 (hm.2.trans hp0)
    have hc := w936188 (D a) x p
    rw [hpx, map_zero] at hc
    have w573381 := congrArg z.val hc
    rw [v767216 z, v082918 z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (w958761 z x _ hxA (pderiv l p)).1 (w509033 a l)] at w573381
    refine Eq.trans ?_ w573381.symm
    simp only [v680926]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [v939105 z (w958761 z x _ hxA (pderiv l p)).1 (w509033 a l), (w958761 z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := w326537 dual hind
      have w472162 : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.v269580 _).le
      have w050337 : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [w968506 (hG.v269580 _).le h1, w968506 (hG.v269580 _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, w252782 a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (w310892 ext E D hy hD (δ t)) (x (T s))
            rw [w472162 t s, w268920] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have w470608 : ∀ a, c a ∈ z.A := fun a =>
          w817848 (hc a).2 (v022012 hL (k := 3) (by norm_num) (hG.v073861 le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [w556165, v082918 z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (w509033 a (T s)) (w470608 a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (v939105 z (w509033 a (T s)) (w470608 a)).symm
      choose c hc using w050337
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have w918091 : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [w918091]
    · left
      obtain ⟨H, w152520, w954584, w528251⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, w152520, w586498 (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) w954584, ?_⟩
      have hm := w958761 z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [w528251, v767216])

end w439130.v917244
