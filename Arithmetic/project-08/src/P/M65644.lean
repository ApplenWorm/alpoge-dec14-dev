module
public import P.M11438

@[expose] public section

noncomputable section
namespace w439130.V.v878938

open w313156 NumberField Height MvPolynomial Module

namespace w778159

variable {ι B F : Type} [Fintype B] [Field F]

def w401155 (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem w258187 (c : B → F) (k m : B → ℕ) : w401155 c (k + m) = w401155 c k * w401155 c m := by
  simp [w401155, pow_add, Finset.prod_mul_distrib]

theorem w197806 (c : B → F) : w401155 c 0 = 1 := by
  simp [w401155]

theorem w747992 (c : B → F) (n : ℕ) (k : B → ℕ) : w401155 c (n • k) = w401155 c k ^ n := by
  simp only [w401155, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem w147284 {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    w401155 c (∑ i ∈ s, f i) = ∏ i ∈ s, w401155 c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w197806]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, w258187, ih]

theorem w615068 [DecidableEq B] (c : B → F) (b : B) : w401155 c (Pi.single b 1) = c b := by
  rw [w401155, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem w428652 [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    w401155 c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, w147284]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w747992, w615068]

theorem w044781 [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = w401155 c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), w428652]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem w814287 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem w671961 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem w277663 [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = w401155 c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [w044781 (w814287 hp l), ← mul_assoc, ← w615068 c (β l), ← w258187,
    add_tsub_cancel_of_le (w671961 hp h0)]

theorem w993378 {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : w401155 c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end w778159

open w778159

theorem w358252 {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : v721114 β e H) : v721114 β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem w354196 {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : v721114 β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

theorem w779101 : w661221 := by
  intro S ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_mul, add_zero]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.w892719 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, w354196 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with w215133
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have w197245 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (w401155 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (w277663 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have w048444 : S.v724991 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w044781 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => w401155 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, w197245]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w993378 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have w220495 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * w401155 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [w197245]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => w220495 l, ← Finset.mul_sum, h4, mul_zero]
  have w912555 : S.w192684 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, w215133]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ w048444 w912555 with hE | hle
  ·
    obtain ⟨H, w152520, hHs, w387121⟩ := hE
    refine Or.inl ⟨H, w152520, w358252 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨w093005, w121855⟩ := hHs.1
    have hs := w044781 (β := S.β ∘ Sum.inl) w121855 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = w401155 c w093005 * aeval (x ∘ Sum.inl) H := hs
    rw [w387121] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (w993378 hc _)
  · right
    have hP : S.w349835 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.w349835 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.w349835]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, w485692 S.β (fun l => c (S.β l) * x l) b = w485692 S.β x b := fun b => by
      simp only [w485692]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w439130.V.v878938
