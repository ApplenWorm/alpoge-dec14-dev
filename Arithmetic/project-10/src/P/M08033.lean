module
public import P.M94187

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w249689
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core w439130.w966260.v542217

namespace w271247
variable {α β σ φ ι : Type} {κ : ℕ}

theorem w796135 (x : ℤ) : 0 ≤ v023688 x := Real.log_nonneg (le_max_left _ _)

theorem w291279 (x y : ℤ) : v023688 (x * y) ≤ v023688 x + v023688 y := by
  unfold v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

def w366165 (B : ℝ) (F : MvPolynomial ι ℤ) : Prop := ∀ a, |((F.coeff a : ℤ) : ℝ)| ≤ B

namespace w366165
variable {B B' : ℝ} {F G : MvPolynomial ι ℤ}

theorem mono (h : w366165 B F) (hB : B ≤ B') : w366165 B' F := fun a => (h a).trans hB

theorem add (h : w366165 B F) (h' : w366165 B' G) : w366165 (B + B') (F + G) := fun a => by
  have : (F + G).coeff a = F.coeff a + G.coeff a := by simp
  rw [this, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h a) (h' a))

theorem v121055 (h : w366165 B F) (h' : w366165 B' G) : w366165 (B + B') (F - G) := fun a => by
  rw [coeff_sub, Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h a) (h' a))

theorem w697647 (b : ι →₀ ℕ) : w366165 1 (monomial b (1 : ℤ)) := fun a => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp

theorem v035194 (h : w366165 B F) (l : ι) : w366165 B (F * X l) := fun a => by
  classical
  rw [coeff_mul_X']
  split_ifs
  · exact h _
  · simpa using (abs_nonneg _).trans (h 0)

theorem rename {ι' : Type} {f : ι → ι'} (hf : Function.Injective f) (h : w366165 B F) : w366165 B (rename f F) := fun a => by
  by_cases h0 : (MvPolynomial.rename f F).coeff a = 0
  · simpa [h0] using (abs_nonneg _).trans (h 0)
  · obtain ⟨b, rfl, -⟩ := coeff_rename_ne_zero f F a h0
    rw [coeff_rename_mapDomain f hf]
    exact h b

theorem w203194 {k Q : ℕ} {J : ℝ} (h : v665907 k (2 * Q + 1) J F) : w366165 (Real.exp (J / (2 * Q + 1))) F := fun a => by
  have h₁ : v023688 (F.coeff a) ≤ J / (2 * Q + 1) := by
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast h.2 a
  exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h₁)

theorem w373745 {k Q : ℕ} {J : ℝ} (w513829 : 4 * Q ≤ J) (hd : F.totalDegree ≤ k) (h : w366165 (3 * Real.exp (J / (2 * Q + 1))) F) :
    v665907 k Q J F := by
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx : 0 ≤ J / (2 * Q + 1) := div_nonneg (by linarith) (by positivity)
  refine ⟨hd, fun a => ?_⟩
  have h₁ : v023688 (F.coeff a) ≤ 2 + J / (2 * Q + 1) := by
    refine (Real.log_le_iff_le_exp (by positivity)).2 (max_le (Real.one_le_exp (by linarith)) ((h a).trans ?_))
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_pos _).le
  have h₂ : (2 * Q + 1) * (J / (2 * Q + 1)) = J := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ hQ]

end w366165

theorem w700968 : Function.Injective (w570199 (α := α) β σ κ) := fun _ _ h => Sum.inl_injective (Sum.inl_injective h)

theorem w052069 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} (e : σ → α) {k E w730600 Q : ℕ} {J : ℝ} (w513829 : 4 * Q ≤ J)
    (hden : v665907 k (2 * Q + 1) J den) (hnum : ∀ l, v665907 k (2 * Q + 1) J (num l)) (w633647 : k + E + κ + 2 ≤ w730600) (i : w287700 β σ κ) :
    v665907 w730600 Q J (v919740 κ den num e E i) := by
  have one : 1 ≤ Real.exp (J / (2 * Q + 1)) :=
    Real.one_le_exp (div_nonneg (le_trans (by positivity) w513829) (by positivity))
  have w766565 : ∀ l : w620892 α β σ κ, w366165 1 (X l) := fun l => w366165.w697647 _
  have dX : ∀ l : w620892 α β σ κ, (X l : MvPolynomial _ ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have w930378 := (w366165.w203194 hden).rename (w700968 (β := β) (σ := σ) (κ := κ))
  have w577489 := (totalDegree_rename_le (w570199 β σ κ) den).trans hden.1
  rcases i with w | j | ⟨b, i⟩
  · refine w366165.w373745 w513829 ((totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_))
      (((w930378.v035194 _).v121055 ((w366165.w203194 (hnum w)).rename w700968)).mono (by linarith))
    · exact (Nat.add_le_add w577489 (dX _)).trans (by omega)
    · exact ((totalDegree_rename_le _ _).trans (hnum w).1).trans (by omega)
  · rw [v919740]
    split_ifs
    · exact w366165.w373745 w513829 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega)) (w577489.trans (by omega))))
        (((w766565 _).v121055 w930378).mono (by linarith))
    · refine w366165.w373745 w513829 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
        ((totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))))) ?_
      · exact (Nat.add_le_add (dX _) (totalDegree_X_pow _ _).le).trans (by omega)
      · rw [mul_comm (X _), X_pow_eq_monomial]
        exact ((w766565 _).v121055 ((w366165.w697647 0).add ((w366165.w697647 _).v035194 _))).mono (by linarith)
  · refine w366165.w373745 w513829 ((totalDegree_sub _ _).trans (max_le ((dX _).trans (by omega))
      ((totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_))))) ?_
    · have : i.1.sum (fun _ => id) = κ := i.2
      exact (Nat.add_le_add (dX _) ((totalDegree_rename_le _ _).trans (totalDegree_monomial_le _ _))).trans (by omega)
    · exact (Nat.add_le_add (dX _) (dX _)).trans (by omega)
    · rw [v919740, mul_comm (X (v594492 b)), rename_monomial]
      exact ((w766565 _).v121055 (((w366165.w697647 _).v035194 _).add ((w766565 _).v035194 _))).mono (by linarith)

def w479701 (z : α ⊕ β → ℤ) (c : Fin 3 → ℤ) (t : w331980 σ κ → ℤ) (w y : w331980 σ κ → w331980 σ κ → ℤ) : w620892 α β σ κ → ℤ :=
  Sum.elim z (Sum.elim c (Sum.elim t (Sum.elim (Function.uncurry w) (Function.uncurry y))))

def v673867 (τ : α ⊕ β → ℝ) (c c' : ℝ) : w620892 α β σ κ → ℝ :=
  Sum.elim τ (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) (Sum.elim (fun _ => c) fun _ => c')))

theorem w096528 {k κ E k' m C a w730600 : ℕ} (hk : 0 < k) (h : w042063 k κ E k' m C a ≤ w730600) :
    k * k' + κ * k + E * (k ^ 2 + 2) + 4 ≤ w730600 ∧ k + (k ^ 2 + 2) + C * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) ≤ w730600 ∧
      4 * m ≤ w730600 ∧ 2 * (k' + k * E + κ + 1) + 2 ≤ w730600 ∧ a ≤ w730600 ∧ k + E + κ + 2 ≤ w730600 := by
  rw [w042063] at h
  obtain ⟨S, hS⟩ : ∃ S, S = k * k' + κ * k + E * (k ^ 2 + 2) + 4 := ⟨_, rfl⟩
  have e : k * k' + κ * k + E * (k ^ 2 + 2) + k + 4 = S + k := by omega
  have hE : k * E ≤ E * (k ^ 2 + 2) := by nlinarith [Nat.mul_le_mul_left E (by nlinarith : k ≤ k ^ 2 + 2)]
  have h4 : 4 ≤ S := by omega
  have h1 : C * S + (k ^ 2 + 2 * k + 1) * (S + k) ≤ (C + 1) * (k + 1) ^ 2 * (S + k) := by
    nlinarith [Nat.zero_le (C * k), Nat.zero_le (C * (k ^ 2 + 2 * k) * (S + k))]
  have h2 : 2 * S + k ^ 2 + 2 * k + 2 ≤ (k ^ 2 + 2 * k + 1) * (S + k) := by
    nlinarith [Nat.mul_le_mul_right S hk, Nat.mul_le_mul_left (k ^ 2) h4, Nat.zero_le (k ^ 2 * k), Nat.mul_le_mul_left k hk]
  rw [e] at h
  rw [← hS]
  omega

theorem w813674 {den : MvPolynomial α ℤ} {num : β → MvPolynomial α ℤ} {e : σ → α} {E : ℕ} {z : α ⊕ β → ℤ} {a : ℤ}
    {t : w331980 σ κ → ℤ} {w y : w331980 σ κ → w331980 σ κ → ℤ}
    (hrel : ∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l))
    (hy : ∀ b i, y b i = t b * eval (fun s => z (.inl (e s))) (monomial i.1 1) + (1 + a * eval (z ∘ .inl) den ^ E) * w b i)
    (i : w287700 β σ κ) :
    eval (w479701 z ![eval (z ∘ .inl) den, a, 1 + a * eval (z ∘ .inl) den ^ E] t w y) (v919740 κ den num e E i) = 0 := by
  rcases i with l | j | ⟨b, i⟩
  · simp only [v919740, map_sub, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hrel l)
  · rw [v919740]
    split_ifs
    · simp only [map_sub, eval_X, eval_rename]
      exact sub_self _
    · simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_X]
      exact sub_self _
  · simp only [v919740, map_sub, map_add, map_mul, eval_X, eval_rename]
    exact sub_eq_zero.2 (hy b i)

theorem w889633 {z : α ⊕ β → ℤ} {c : Fin 3 → ℤ} {t : w331980 σ κ → ℤ} {w y : w331980 σ κ → w331980 σ κ → ℤ} {τ : α ⊕ β → ℝ}
    {x x' J : ℝ} (hz : ∀ l, v023688 (z l) ≤ τ l * J ∧ τ l ≤ x) (hc : ∀ j, v023688 (c j) ≤ x * J) (ht : ∀ b, v023688 (t b) ≤ x * J)
    (hw : ∀ b i, v023688 (w b i) ≤ x * J) (hy : ∀ b i, v023688 (y b i) ≤ x' * J) (hx : x' ≤ x) (l : w620892 α β σ κ) :
    v023688 (w479701 z c t w y l) ≤ v673867 τ x x' l * J ∧ v673867 τ x x' l ≤ x := by
  rcases l with l | j | b | ⟨b, i⟩ | ⟨b, i⟩
  exacts [hz l, ⟨hc j, le_rfl⟩, ⟨ht b, le_rfl⟩, ⟨hw b i, le_rfl⟩, ⟨hy b i, hx⟩]

theorem w325082 [Fintype φ] (z : ι → ℤ) (lv : ι) (w573261 : φ → ι) {w730600 Q a : ℕ} {J : ℝ} {γ : ℕ → ℝ} (w513829 : 4 * Q ≤ J)
    (h1 : 1 ≤ w730600) (ha : a ≤ w730600) (w573381 : 0 < z lv ∧ v023688 (z lv) ≤ w730600 * J) (hu : ∀ f, 0 < z (w573261 f) ∧ v023688 (z (w573261 f)) ≤ w730600 * J)
    (hcop : Pairwise fun f f' => IsCoprime (z (w573261 f)) (z (w573261 f'))) (hγ : ∀ j, 0 ≤ γ j)
    (w586492 : γ 0 + 1 / w730600 ≤ v023688 (z lv) / J) (g1 : γ 1 + 1 / w730600 ≤ a * ∑ f, v023688 (z (w573261 f)) / J) (g2 : γ 2 + 1 / w730600 ≤ v023688 (z lv) / J) :
    ∀ j < 3, (∀ f, v665907 w730600 Q J (w683356 (X lv) (fun f => X (w573261 f)) j f) ∧ w683356 1 (fun _ => a) j f ≤ w730600 ∧
        0 < eval z (w683356 (X lv) (fun f => X (w573261 f)) j f) ∧ v023688 (eval z (w683356 (X lv) (fun f => X (w573261 f)) j f)) ≤ w730600 * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (w683356 (X lv) (fun f => X (w573261 f)) j f))
        (eval z (w683356 (X lv) (fun f => X (w573261 f)) j f'))) ∧ 0 ≤ γ j ∧
      γ j + 1 / w730600 ≤ ∑ f, (w683356 1 (fun _ => a) j f : ℕ) * (v023688 (eval z (w683356 (X lv) (fun f => X (w573261 f)) j f)) / J) := by
  have w847787 : 0 ≤ J := le_trans (by positivity) w513829
  have w673706 : ∀ b : ι →₀ ℕ, (monomial b (1 : ℤ)).totalDegree ≤ 1 → v665907 w730600 Q J (monomial b 1) := fun b hb =>
    w366165.w373745 w513829 (hb.trans h1) ((w366165.w697647 b).mono (by
      linarith [Real.one_le_exp (show 0 ≤ J / (2 * Q + 1) by positivity)]))
  have w275761 : v665907 w730600 Q J (1 : MvPolynomial ι ℤ) := w673706 0 (by simp)
  have w190792 : ∀ l, v665907 w730600 Q J (X l : MvPolynomial ι ℤ) := fun l => w673706 _ (totalDegree_X l).le
  have w529965 : v023688 1 = 0 := by simp [v023688]
  have w937569 : (0 : ℝ) ≤ w730600 * J := by positivity
  intro j hj
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  all_goals refine ⟨?_, ?_, hγ _, ?_⟩
  · rintro (_ | f) <;> simp [w683356, w275761, w190792, h1, w573381, w529965, w937569]
  · rintro (_ | f) (_ | f') h <;> simp_all [w683356, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, w683356, w529965] using w586492
  · rintro (_ | f) <;> simp [w683356, w275761, w190792, h1, ha, hu, w529965, w937569]
  · rintro (_ | f) (_ | f') h
    · exact absurd rfl h
    · simp [w683356, isCoprime_one_left]
    · simp [w683356, isCoprime_one_right]
    · simp only [w683356, eval_X]
      exact hcop fun e' => h (congrArg some e')
  · simpa [Fintype.sum_option, w683356, w529965, Finset.mul_sum] using g1
  · rintro (_ | f) <;> simp [w683356, w275761, w190792, h1, w573381, w529965, w937569]
  · rintro (_ | f) (_ | f') h <;> simp_all [w683356, isCoprime_one_left, isCoprime_one_right]
  · simpa [Fintype.sum_option, w683356, w529965] using g2

open w047437

theorem w064473 {p : ℕ} [Fact p.Prime] {n : ℕ} (lv : ι) (w573261 : φ → ι) (a : ℕ) :
    (fun j f => w199037 p (fun _ => n) (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _)
      (w683356 (X lv) (fun f => X (w573261 f)) j f)) ^ w683356 1 (fun _ => a) j f) =
      w683356 (w899055 p n _ (X lv)) fun f => w899055 p n _ (X (w573261 f)) ^ a := by
  funext j f
  rcases j with _ | _ | j <;> rcases f with _ | f <;> simp [w683356, w251281]

theorem w762556 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) {z : α ⊕ β → ℤ} {den : MvPolynomial α ℤ}
    (hd : ((eval (z ∘ .inl) den : ℤ) : w080701.w702044 p) ≠ 0) : w445050 p (w080701.w702044 p) n (β := β) (up p den) ≠ 0 := fun h => by
  have h₁ := w834034 hn (w664217 p (w080701.w702044 p) z) den
  have h₂ := w104209 (Int.castRingHom (WittVector p (w080701.w702044 p))) (z ∘ .inl) den
  rw [h, map_zero] at h₁
  refine hd ?_
  rw [← map_intCast (w541857 p n (w080701.w702044 p)), h₁]
  exact congrArg _ h₂

theorem w229394 [Fintype (w331980 σ κ)] [DecidableEq (w331980 σ κ)] {K : Type} [Field K] {h : MvPolynomial σ K}
    (hh : h.IsHomogeneous κ) {y : w331980 σ κ → w331980 σ κ → ℤ} (w557112 : (((Matrix.of y).det : ℤ) : K) ≠ 0)
    (h0 : ∀ b, ∑ i : w331980 σ κ, h.coeff i.1 * (y b i : K) = 0) : h = 0 := by
  have hc : (fun i : w331980 σ κ => h.coeff i.1) = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero (M := (Int.castRingHom K).mapMatrix (Matrix.of y)) ?_ ?_
    · rw [← RingHom.map_det]
      exact w557112
    · funext b
      rw [Pi.zero_apply, ← h0 b]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact (w859984 hh).trans (Finset.sum_eq_zero fun i _ => by rw [show h.coeff i.1 = 0 from congrFun hc i, zero_smul])

end w271247
open w271247 w047437

theorem w619057 : w766367 := by
  intro hT h3 hB w886819 w497603 α β σ φ _ _ _ _ _ n k t κ E k' m J₁ C₁ w730600 w205314 w993658 _ _ hn hk hm hAlg w742125 w170365 w633647
    J z den num e u τ γ M w513829 he hz hden hnum w579870 hrel hu hcop hγ hsum hM w354958 hP
  by_contra hno
  obtain ⟨c1, c2, w915672, w905775, w383179, w550517⟩ := w096528 hk w633647
  obtain ⟨a, ha⟩ : ∃ a, a = k * (k * t + 1) := ⟨_, rfl⟩
  rw [← ha] at hAlg w383179
  push_cast at w513829
  have p1 : (0 : ℝ) ≤ w205314 := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have w042049 : (0 : ℝ) ≤ k * Fintype.card α := by positivity
  have w182631 : (0 : ℝ) ≤ w993658 := Nat.cast_nonneg _
  have w585370 : 1 ≤ J := by linarith only [w513829, p1, p2, w042049, w182631]
  have w755196 : 4 * w993658 ≤ J := by linarith only [w513829, p1, p2, w042049, w182631]
  have w847787 : 0 < J := one_pos.trans_le w585370
  have w450000 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have m1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have w241723 : (k : ℝ) ≤ w730600 := Nat.cast_le.2 (by omega)
  have w973183 : ∀ l, v023688 (z l) ≤ k * J := fun l => (hz l).1.trans (mul_le_mul_of_nonneg_right (hz l).2.2 w847787.le)
  have w903079 : v023688 (eval (z ∘ .inl) den) ≤ (k ^ 2 + 2) * J := by
    have := w497603 α den (z ∘ .inl) k J (k * J) hden.1 w847787.le (by positivity) (fun b => le_trans
      (le_mul_of_one_le_left (w796135 _) (Nat.one_le_cast.2 (Nat.succ_pos _))) (hden.2 b)) fun l => w973183 _
    linarith only [this, w513829, p1, p2, w182631]
  obtain ⟨a', v0, w623244, w010297, w910615⟩ := w886819 _ E ((k * k' + κ * k + 2) * J) w579870 (by positivity)
  have w087246 : (0 : ℝ) ≤ k * k' * J := by positivity
  have w105579 : (0 : ℝ) ≤ κ * k * J := by positivity
  have w358612 : (0 : ℝ) ≤ E * (k ^ 2 + 2) * J := by positivity
  obtain ⟨t', w, y, hy, w557112, w492696, w240261⟩ := w742125 J (fun s => z (.inl (e s))) _ (by linarith only [w513829, p1, w042049, w182631])
    (fun s => w973183 _) v0 (by linarith only [w623244, w087246]) hno
  have w192203 := w813674 hrel hy
  generalize 1 + a' * eval (z ∘ .inl) den ^ E = v at v0 w623244 w010297 w492696 w240261 w192203
  have vS : v023688 v ≤ (k * k' + κ * k + E * (k ^ 2 + 2) + 4) * J := by
    linarith only [w010297, w585370, mul_le_mul_of_nonneg_left w903079 (Nat.cast_nonneg (α := ℝ) E)]
  have w250134 : (k * k' + κ * k + E * (k ^ 2 + 2) + 4 : ℝ) * J ≤ w730600 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast c1) w847787.le
  have w811915 : v023688 v ≤ w730600 * J := vS.trans w250134
  have w849597 : (k ^ 2 + 2 : ℝ) * J ≤ w730600 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ^ 2 + 2 ≤ w730600)) w847787.le
  have w258653 : 1 / (4 * (m : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [m1])
  have m0 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
  have w809457 : k * k' + 2 ≤ v023688 v / J := (le_div_iff₀ w847787).2 (by linarith only [w623244, w105579])
  have w560565 : v023688 v / J ≤ w730600 := (div_le_iff₀ w847787).2 w811915
  have w449888 : (0 : ℝ) ≤ k * k' := by positivity
  have w982984 : 1 / (w730600 : ℝ) ≤ 1 / (4 * m) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast w915672)
  have w986238 : (a : ℝ) * (1 / k) = k * t + 1 := by
    rw [ha]
    push_cast
    field_simp
  obtain ⟨γ₂, w880602⟩ : ∃ x, x = v023688 v / J - 1 / (4 * m) := ⟨_, rfl⟩
  have g2 : 0 ≤ γ₂ := by linarith only [w880602, w809457, w449888, w258653]
  have w888827 : v023688 v - J / (4 * m) = γ₂ * J := by
    rw [w880602]
    field_simp
  obtain ⟨G, w400965, w979360, G2, w892023⟩ : ∃ G : ℕ → ℝ, G 0 = k * k' ∧ G 1 = a * γ + k * t ∧ G 2 = γ₂ ∧ ∀ j, 0 ≤ G j :=
    ⟨fun j => if j = 0 then k * k' else if j = 1 then a * γ + k * t else γ₂, rfl, rfl, rfl, fun j => by
      dsimp only
      split_ifs <;> positivity⟩
  obtain ⟨p, hp, w729626, hkp, hF⟩ := w170365 J (w479701 z ![eval (z ∘ .inl) den, a', v] t' w y) (v919740 κ den num e E)
    (w683356 (X (w482155 2)) fun f => X (w570199 β σ κ (u f))) (w683356 1 fun _ => a) (v673867 τ w730600 γ₂) G
    (M * eval (z ∘ .inl) den * (Matrix.of y).det) (by linarith only [w513829, p2, w042049, w182631])
    (w889633 (fun l => ⟨(hz l).1, (hz l).2.2.trans w241723⟩)
      (Fin.forall_fin_succ.2 ⟨w903079.trans w849597, Fin.forall_fin_two.2 ⟨w910615.trans (by linarith only [w250134, w358612, w585370]), w811915⟩⟩)
      (fun b => (w240261 b b).2.1.trans w811915) (fun b i => (w240261 b i).2.2.trans w811915) (fun b i => (w240261 b i).1.trans_eq w888827)
      (by linarith only [w880602, w560565, m0]))
    (fun i => ⟨w052069 e w755196 hden hnum w550517 i, w192203 i⟩)
    (w325082 _ _ _ w755196 (by omega) w383179 ⟨v0, w811915⟩ (fun f => ⟨hu f, (w973183 _).trans (mul_le_mul_of_nonneg_right w241723 w847787.le)⟩) hcop w892023
      (show _ ≤ v023688 v / J by linarith only [w400965, w809457, w982984, w258653])
      (show _ ≤ a * ∑ f, v023688 (z (.inl (u f))) / J by
        linarith only [w979360, w986238, w982984, w258653, mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) a)])
      (show _ ≤ v023688 v / J by linarith only [G2, w880602, w982984]))
    (mul_ne_zero (mul_ne_zero hM w579870) w557112)
    (by
      have : (k + (k ^ 2 + 2) + C₁ * (k * k' + κ * k + E * (k ^ 2 + 2) + 4) : ℝ) * J ≤ w730600 * J :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast c2) w847787.le
      linarith only [this, w354958, w903079, w492696, w291279 (M * eval (z ∘ .inl) den) (Matrix.of y).det,
        w291279 M (eval (z ∘ .inl) den), mul_le_mul_of_nonneg_left vS (Nat.cast_nonneg (α := ℝ) C₁)])
  have w866192 : ∀ x : ℤ, x ∣ M * eval (z ∘ .inl) den * (Matrix.of y).det → (x : w080701.w702044 p) ≠ 0 := fun x hx h =>
    w729626 (((CharP.intCast_eq_zero_iff _ p x).1 h).trans hx)
  obtain ⟨P, w261715, w660186⟩ := hP p (by omega) fun h => w729626 ((h.mul_right _).mul_right _)
  have w621437 : ∀ {F : MvPolynomial α ℤ}, F.totalDegree ≤ k → (up p F).totalDegree ≤ k := fun hF =>
    (Finset.sup_mono (support_map_subset _ _)).trans hF
  obtain ⟨𝒳, out⟩ := hAlg p (by omega) _ α β σ φ _ _ e u P le_rfl he (w621437 hden.1) (fun l => w621437 (hnum l).1)
    (w762556 hn (w866192 _ ((dvd_mul_left _ _).mul_right _))) w660186
  obtain ⟨h, h0, hh, w532567⟩ := w992909 hT h3 hB hn hk hden.1 out (τ := v673867 τ w730600 γ₂) (γ := G)
    (fun l => (hz l).2) hγ w261715 w400965 w979360 (w892023 2) (fun _ _ => G2.ge) w905775
  rw [w064473] at hF
  refine h0 (w229394 hh (w866192 _ (dvd_mul_left _ _)) fun b => ?_)
  have := hF _ (w532567 b)
  simp only [map_sum, map_smul, w825415, w117167 hn, w664217, map_intCast, smul_eq_mul] at this
  exact this

theorem w783677 : w065807 := by
  intro h3 hB w886819 w497603 w742125 w170365 hSM hT hAlg α β σ φ _ _ _ _ _ n k hn hk
  obtain ⟨t, ht⟩ := hAlg (Fintype.card σ) n k hn
  obtain ⟨κ, E, k', hA⟩ := ht (k * (k * t + 1))
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₁, C₁, _, _, hS⟩ := w742125 hSM σ κ (m + 1) k m.succ_pos
  obtain ⟨w730600, w633647⟩ : ∃ w730600, w730600 = w042063 k κ E k' (m + 1) C₁ (k * (k * t + 1)) + Fintype.card (w620892 α β σ κ) +
    Fintype.card (w287700 β σ κ) + Fintype.card (Option φ) + n + 3 := ⟨_, rfl⟩
  have sq : w730600 ≤ 4 * w730600 ^ 2 := by nlinarith
  obtain ⟨J₀, Q, hC⟩ := w170365 (w620892 α β σ κ) (w287700 β σ κ) (Option φ) n 3 (4 * w730600 ^ 2) (by omega) (by omega) (by omega) hn
    (by omega) (by omega)
  refine ⟨J₀ + J₁ + k * Fintype.card α + 4 * Q + 1, 2 * Q + 1, fun J z den num e u τ γ M h1 h2 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580 => ?_⟩
  obtain ⟨H, H0, w391041, w357067, w891873⟩ := w619057 hT h3 hB w886819 w497603 α β σ φ n k t κ E k' (m + 1) J₁ C₁ w730600 J₀ Q hn hk m.succ_pos hA hS
    (w734837 (by omega) hC) (by omega) J z den num e u τ γ M h1 h2 h4 h5 w911673 h7 w376869 w004267 w754179 w206190 h12 h13 w428469 w147580
  exact ⟨H, H0, w391041, ⟨w357067.1, fun b => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 m.le_succ) (w796135 _)).trans (w357067.2 b)⟩, w891873⟩

end w439130.w966260.w249689
