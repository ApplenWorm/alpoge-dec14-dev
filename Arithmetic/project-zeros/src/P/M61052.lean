module

public import P.M72789

@[expose] public section

open Finset

namespace w357961.v100803

open w043413

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def w352358 (J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → (∀ v, X v) → ℚ), (n : ℝ) ≤ J ∧ S = ∑ t, R t ∧
    ∀ t, w476846 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {J J' H H' : ℝ}

namespace w352358

theorem v131655 {τ : Type} [Fintype τ] (R : τ → (∀ v, X v) → ℚ) (w513829 : (Fintype.card τ : ℝ) ≤ J)
    (hS : S = ∑ t, R t) (hR : ∀ t, w476846 H (R t) T ∧ ∀ x, |(R t x : ℝ)| ≤ H) : w352358 J H S T := by
  exact ⟨_, R ∘ (Fintype.equivFin τ).symm, w513829, hS.trans (Equiv.sum_comp _ R).symm, fun i => hR _⟩

theorem mono (h : w352358 J H S T) (w513829 : J ≤ J') (hH : H ≤ H') : w352358 J' H' S T := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn.trans w513829, hS, fun t => ⟨(hR t).1.mono hH, fun x => ((hR t).2 x).trans hH⟩⟩

theorem w214213 (h : w352358 J H S T) (h' : w476846 H' T U) : w352358 J (H * H') S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  refine ⟨n, R, hn, hS, fun t => ⟨(hR t).1.trans h', fun x => ?_⟩⟩
  exact ((hR t).2 x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans ((hR t).2 x)) h'.v207317)

theorem w125422 (h : w352358 J H S T) (h' : w356815 T U) : w352358 J H S U := by
  obtain ⟨n, R, hn, hS, hR⟩ := h
  exact ⟨n, R, hn, hS, fun t => ⟨(hR t).1.w125422 h', (hR t).2⟩⟩

theorem v121055 (h : w352358 J H T U) (g : ∀ v, X v → Y v) (hS : ∀ x, S x = T fun v => g v (x v)) :
    w352358 J H S U := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  refine ⟨n, fun t x => R t fun v => g v (x v), hn, funext fun x => by simp [hS, Finset.sum_apply],
    fun t => ⟨(w356815.sub' g fun _ => rfl).w214213 (hR t).1, fun x => (hR t).2 _⟩⟩

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (X i v)] [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ}
    {T : ∀ i, (∀ v, Y i v) → ℚ} {J H : ι → ℝ}
    (h : ∀ i, w352358 (J i) (H i) (S i) (T i)) : w352358 (∏ i, J i) (∏ i, H i) (w127807 S) (w127807 T) := by
  choose n R hn hS hR using h
  refine v131655 (τ := ∀ i, Fin (n i)) (fun f => w357961.w127807 fun i => R i (f i)) ?_ ?_
    fun f => ⟨w476846.w127807 fun i => (hR i (f i)).1, fun z => ?_⟩
  · simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
    gcongr
    exact hn _
  · funext z
    simp only [w357961.w127807, hS, Finset.sum_apply, Fintype.prod_sum]
  · simp only [w357961.w127807, Rat.cast_prod, abs_prod]
    gcongr
    exact (hR _ _).2 _

protected theorem w857491 (h : w352358 J H S T) (n : ℕ) : w352358 (J ^ n) (H ^ n) (w857491 n S) (w857491 n T) := by
  exact (w352358.w127807 (ι := Fin n) fun _ => h).mono (by simp) (by simp)

protected theorem w595371 {X' Y' : V → Type} [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
    {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w352358 J H S T) (h' : w352358 J' H' S' T') :
    w352358 (J * J') (H * H') (w595371 S S') (w595371 T T') := by
  obtain ⟨n, R, hn, rfl, hR⟩ := h
  obtain ⟨n', R', hn', rfl, hR'⟩ := h'
  refine v131655 (τ := Fin n × Fin n') (fun p => w357961.w595371 (R p.1) (R' p.2)) ?_ ?_
    fun p => ⟨(hR p.1).1.w595371 (hR' p.2).1, fun z => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul hn hn' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hn)
  · funext z
    simp only [w357961.w595371, Finset.sum_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
  · simp only [w357961.w595371, Rat.cast_mul, abs_mul]
    exact mul_le_mul ((hR p.1).2 _) ((hR' p.2).2 _) (abs_nonneg _)
      (zero_le_one.trans (hR p.1).1.v207317)

variable [Nonempty V]

theorem w725465 {A : Type} [Fintype A] [DecidableEq A] (h : v949032 S (w595371 (w472680 (A := A) univ) T)) :
    ∃ H, 1 ≤ H ∧ w352358 (Fintype.card A) H S T := by
  obtain ⟨H, q, hq, w006533, hz⟩ := h.w097677
  obtain ⟨R, hR, hRT⟩ := hz.v378646
  have w190203 : (q : ℚ) ≠ 0 := by positivity
  have hl : 0 ≤ ∑ a, v596482 (R a) := sum_nonneg fun a _ => w271042 _
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨H + ∑ a, v596482 (R a), by linarith, v131655 (fun a => (q : ℚ)⁻¹ • R a) le_rfl ?_
    fun a => ⟨⟨q, hq, by linarith, by rw [smul_inv_smul₀ w190203]; exact hRT a⟩, fun x => ?_⟩⟩
  · rw [← Finset.smul_sum, ← hR, inv_smul_smul₀ w190203]
  calc _ ≤ |(R a x : ℝ)| := by
        simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ w094685)
    _ ≤ v596482 (R a) := single_le_sum (fun y _ => abs_nonneg ((R a y : ℚ) : ℝ)) (mem_univ x)
    _ ≤ ∑ b, v596482 (R b) := single_le_sum (fun b _ => w271042 (R b)) (mem_univ a)
    _ ≤ _ := by linarith

theorem w151806 (S : (∀ v, X v) → ℚ) (hT : T ≠ 0) :
    ∃ H, 1 ≤ H ∧ w352358 (Fintype.card (∀ v, X v)) H S T := by
  classical
  have h1 := v949032.v376523 (X := fun _ => Unit) (fun _ _ => (1 : ℚ)) hT
  have h2 : v949032 S (w472680 (A := ∀ v, X v) univ) := v949032.v791575 S id fun x _ => ⟨x, rfl⟩
  exact w725465 ((v949032.sub' (fun v x => (x, ())) fun x => by simp [w595371]).trans (h2.w595371 h1))

theorem v879051 (hT : T ≠ 0) {η : ℝ} (hη : 0 ≤ η) {m J : ℕ} (hm : 0 < m)
    (w513829 : (J : ℝ) ≤ Real.exp (η * m))
    (h : v949032 (w857491 m S) (w595371 (w472680 (A := Fin J) univ) (w857491 m T))) :
    ∃ K H : ℝ, 0 < K ∧ 1 ≤ H ∧
      ∀ n : ℕ, w352358 (K * Real.exp (η * n)) (H ^ n) (w857491 n S) (w857491 n T) := by
  obtain ⟨H₀, w004413, h₀⟩ := w151806 S hT
  obtain ⟨H₁, hH₁, h₁⟩ := w725465 h
  refine ⟨((Fintype.card (∀ v, X v) : ℝ) + 1) ^ m, H₀ * H₁, by positivity,
    one_le_mul_of_one_le_of_one_le w004413 hH₁, fun n => ?_⟩
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < m ∧ n = l * m + r :=
    ⟨n / m, n % m, Nat.mod_lt _ hm, (Nat.div_add_mod' n m).symm⟩
  obtain ⟨g₀, g₁, hg⟩ := w979757 l m r S
  refine ((((h₀.w857491 r).w595371 (h₁.w857491 l)).v121055 (fun v y => (g₀ v y, g₁ v y)) hg).w125422
    (by rw [add_comm]; exact ((w356815.v419109 _).w595371 (w019502 T l m).2).trans (w571527 T r _).2)).mono ?_ ?_
  · rw [Fintype.card_fin]
    gcongr ?_ * ?_
    · exact (pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
    · exact (pow_le_pow_left₀ (by positivity) w513829 l).trans
        (by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
            nlinarith [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) r)])
  · rw [mul_pow]
    gcongr ?_ * ?_ <;> apply pow_le_pow_right₀ <;> nlinarith

end w352358

end w357961.v100803
