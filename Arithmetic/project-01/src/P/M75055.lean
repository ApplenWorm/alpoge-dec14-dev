import P.M36641

set_option autoImplicit false
noncomputable section
namespace w675311.E.w459039
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852

theorem v363833 {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : w032377) {Γ Δ : w632472} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, w707904 (V a)] [∀ a, w707904 (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem v662648 (m : v838904 Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : w309431 (Γ.w899098 J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : w063846 Δ j) : w309431 Δ fun z => G (σ z) (j z) :=
  (w462872 K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : w568236 Γ V)
include t
theorem w596062 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ z, V (σ z), w063846 Δ i → w418122 Δ fun z => Φ (σ z) (i z)) : w418122 Γ fun a => ∃ i, Φ a i :=
  w758238 K t (P := fun z => Φ z.1 z.2) (h _ _ (v653153 K Γ V) _ (v933449 K Γ V))
theorem w233073 {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ i : ∀ z, V (σ z), w063846 Δ i → w193074 Δ fun z => F (σ z) (i z)) : w193074 Γ fun a => ∑ i, F a i :=
  w942729 K t (F := fun z => F z.1 z.2) (h _ _ (v653153 K Γ V) _ (v933449 K Γ V))
theorem w748945 {y : ∀ a, V a → ℂ} (h : w295602 Γ y) : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  w179868 K (eq K (v514491 K Γ) (v356603 K _)) (w596062 K (w864074 K (w454046 K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (w191004 K (v879687 K (w454046 K Γ fun _ => Unit) m) h hi) (w485854 K m (v514491 K Γ)))
theorem v111333 (w512847 : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : w309431 Γ q) : w418122 Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  v694194 (w623312 K (w349486 K Γ) (v825352 K ((K.w455305 Γ V t).2 q h).2.1 w512847)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem w432057 (h : w309431 Γ q) (h' : w309431 Γ f) : w418122 Γ fun a => q a = f a := v694194 (w623312 K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem w095070 (h : w309431 Γ q) : w418122 Γ fun a => q a = 0 := v694194 (w623312 K t (eq K h.2 (v356603 K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem w390524 (h : w309431 Γ q) (hb : w417231 Γ b) : w418122 Γ fun a => (q a).totalDegree ≤ b a :=
  v694194 (w139685 K (w354098 K (w983405 K t) hb) (Φ := fun a c => q a = v752736 c) fun Δ _ m c hc => w432057 K (w864074 K m t) (w462872 K m h) (((K.w455305 Δ _ (w864074 K m t)).1 _ (w408590 K m hb)).2.1 c hc))
    fun a => ((K.w455305 Γ V t).1 b hb).1 a _
theorem hom (h : w309431 Γ q) (hb : w417231 Γ b) : w418122 Γ fun a => (q a).IsHomogeneous (b a) :=
  v694194 (w691979 K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (w233073 K (w864074 K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => v665522 K (w191004 K m' hx hi)
      (w130823 K (w864074 K (v879687 K m m') t) (w590837 K (w864074 K (v879687 K m m') t) (w462872 K (v879687 K m m') h) hi) (w119351 K m' hx)))
    (v665522 K (w482155 K (w408590 K m hb)) (w130823 K (w864074 K m t) (w462872 K m h) hx))) fun _ => v363833 _ _
variable [∀ a, Fintype (J a)] (t' : w568236 Γ J) (hb : w417231 Γ b)
include t' hb
theorem w959722 {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), v838904 Γ Δ σ →
    (w309431 (Δ.w899098 fun z => J (σ z)) fun z => q z.1 z.2) → w418122 Δ fun z => P (σ z) (q z)) : w418122 Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine v694194 (w139685 K (w917920 K t' (w354098 K (w983405 K t) hb)) (Φ := fun a c => P a fun j => v752736 fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.w455305 Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := v653153 K Δ fun z => J (σ z)
    exact ((K.w455305 _ _ (w864074 K (v879687 K m m') t)).1 _ (w408590 K (v879687 K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (w834566 K (w119351 K m' hc) (v933449 K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.w455305 Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem w350410 {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : w309431 (Γ.w899098 J) fun z => H z.1 z.2) (w512847 : v568754 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : w309431 Γ f) :
    w418122 Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  v694194 (w959722 K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => w464246 K
    (w465623 K (w864074 K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => v111333 K (w864074 K (v879687 K m m') t) (pS K (v879687 K m m') w512847) (v662648 K m' hq hj))
    (w691979 K (w864074 K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (w130823 K (w864074 K (v879687 K m m') t) (w462872 K (v879687 K m m') hf) hx)
      (w233073 K (w864074 K (v879687 K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        v665522 K (w130823 K (w864074 K (v879687 K m (v879687 K m' m'')) t) (v662648 K (v879687 K m' m'') hq hj) (w119351 K m'' hx)) (w130823 K (w864074 K (v879687 K m (v879687 K m' m'')) t) (v662648 K (v879687 K m (v879687 K m' m'')) hH hj) (w119351 K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end w675311.E.w459039
