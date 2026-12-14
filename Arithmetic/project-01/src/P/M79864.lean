import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E.w590838
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852

variable (K : w032377) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, w707904 (J a)] [∀ a, w707904 (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem w076372 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : w063846 Δ j) : w309431 Δ fun b => G (σ b) (j b) :=
  (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem w021605 (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : v838904 Γ Δ σ) (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) : w309431 (Δ.w899098 fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (w076372 K G (v879687 K m (v653153 K Δ fun b => J (σ b))) h (v933449 K Δ fun b => J (σ b)) :)
theorem w664957 (hn : w417231 Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ m : Δ.α → ℕ, w417231 Δ m → w418122 Δ fun b => Φ (σ b) (m b)) :
    w418122 Γ fun a => ∀ m ≤ n a, Φ a m :=
  v694194 (v713283 K (w106960 K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => v713283 K (h Δ σ m k hk))) fun _ => by simp
theorem v873229 (h : w417231 Γ n) : w417231 Γ fun a => n a + 1 := (w317951 K h (w220534 1) :)
theorem w512810 (Γ : w632472) : v568754 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := v694194 (eq K (v356603 K _) (v356603 K _)) fun _ => by simp
theorem w390845 (h : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : w193074 Γ t) : w418122 Γ fun a => t a ∈ Z a :=
  (v509008 K (w349486 K Γ) h (x := fun a _ => t a) (w485854 K (v653153 K Γ fun _ => Unit) ht) :)
theorem v454453 (h : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : w417231 Γ e) (ht : w193074 Γ t) :
    w418122 Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := v873229 K he
  refine w139685 K (w616670 K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := w616670 K (w408590 K m e1)
  have a := w465623 K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => w390845 K (Z := fun b => Z (σ (τ b))) (pS K (v879687 K m m') h) (w191004 K m' hc hk)
  have b := w942729 K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (v665522 K hc (w857491 K (w485854 K (v879687 K m (v653153 K Δ _)) ht) (w506766 K (v933449 K Δ _))))
  exact w464246 K a (eq K (w857491 K (w485854 K m ht) (w408590 K m e1)) b)
theorem w715738 [∀ a, Fintype (J a)] (y : w568236 Γ J) (hN : w417231 Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : w309431 (Γ.w899098 J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : w632472) (σ : Δ.α → Γ.α), v838904 Γ Δ σ → ∀ t, w193074 Δ t → w418122 Δ fun b => R (σ b) (t b)) : w418122 Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := w616670 K hN
  refine v694194 (w139685 K (w917920 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine w139685 K (w864074 K m (w917920 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := v879687 K m m₁
  refine w465623 K (w864074 K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have w066881 := v879687 K m1 m₂
  have row := w834566 K (w119351 K (v879687 K m₁ m₂) hp) hi
  have a := w465623 K (w864074 K w066881 y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun w364811 σ₃ m₃ j hj =>
    eq K (w130823 K (w864074 K (v879687 K w066881 m₃) v) (w076372 K G (v879687 K w066881 m₃) hG hj) (w119351 K m₃ row)) (v356603 K _)
  refine w464246 K a (w465623 K (w864074 K w066881 v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun w364811 σ₃ m₃ j hj => ?_)
  have w894543 := v879687 K w066881 m₃
  have w := v653153 K w364811 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := w942729 K (w864074 K w894543 v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (v665522 K (w119351 K m₃ row) (w191004 K (v879687 K (v879687 K m₂ m₃) w) hp' (w237790 K (v933449 K w364811 _) (w184345 K w hj))))
  have w514551 := w184345 K m₃ hi
  have c := (K.w780666.1 w364811 _ _ (v379739 K w364811) (v356603 K w364811)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (w544493 K w514551 hj)
  exact w464246 K (eq K b c) (w464246 K (hR _ _ w894543 _ (w191004 K m₃ row hj)) (hR _ _ w894543 _ (w191004 K (v879687 K m₂ m₃) hp' (w237790 K w514551 hj))))
end w675311.E.w590838
