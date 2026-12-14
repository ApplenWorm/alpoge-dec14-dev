import P.M84930
import P.M93931
import P.M20114
import P.M77392
import P.M13585

set_option autoImplicit false
noncomputable section
namespace w399838.w922160.w345090
open w581521 MvPolynomial w909238 w399838.w558391 w399838.K w693945
variable {σ τ : Type} [Fintype σ] [Fintype τ] {N : ℕ}

theorem w534536 (b : w524132 N) (c : Fintype.card τ ≤ N) (c' : Fintype.card σ ≤ N) {P : σ → MvPolynomial τ ℂ} (p : ∀ i, v071449 N (P i))
    {H : MvPolynomial σ ℂ} (h : v071449 N H) : ∃ Q, v071449 (A 1 N) Q ∧ ∀ x, eval x Q = eval (v644959 P x) H := by
  obtain ⟨Q, w087246, w105579⟩ := (v783589.w455305 ℂ _ _ N b ((Q.H.w405148 _).trans_le c) ((Q.H.w405148 _).trans_le c')).2.2.2.2.1 _ _ _ (w881619.w287858.w758478 p)
    (w881619.w287858.w758478 (a := fun _ : Unit => H) fun _ => h) ((), ())
  exact ⟨rename (Prod.fst : τ × Unit → τ) Q, w060607.w100780 (fun _ _ e => Prod.ext e rfl) w087246, fun x =>
    (eval_rename (Prod.fst : τ × Unit → τ) x Q).trans (w105579 x).symm⟩
theorem w396367 (p v : σ → ℂ) (g : MvPolynomial σ ℂ) : HasDerivAt (fun t : ℂ => eval (p + t • v) g) (∑ i, eval p (pderiv i g) * v i) 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add f g a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X f j a =>
    convert a.fun_mul (((hasDerivAt_id' (0 : ℂ)).mul_const (v j)).const_add (p j)) using 1
    · simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, zero_smul, add_zero, zero_mul,
      one_mul, Finset.sum_mul]
    rw [add_comm, Finset.sum_eq_single j (f := fun i => eval p f * eval p (pderiv i (X j)) * v i) (fun i _ n => by simp [pderiv_X_of_ne n.symm])
      (by simp), pderiv_X_self, map_one, mul_one]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by ring)

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w606759 : w056619 := by
  rintro B ι κ _ _ Y Z Θ b w774495 c d w136914 _ ⟨y₀, u₀, s₀, s0, rfl⟩
  classical
  have c' : Fintype.card (κ ⊕ ι) ≤ b := Fintype.card_sum.trans_le (by omega)
  have I := by
    have : w219439 (w407511 w774495) (Fintype.card κ) 0 := ⟨le_add_self.trans c⟩
    have : w219439 (w407511 w774495) (Fintype.card ι) 0 := ⟨le_self_add.trans c⟩
    have := (w673381.v376620 (s := w407511 w774495) d).comp
    exact ((v783589.w001567 Unit (κ ⊕ ι) (A 1 b) (fun p => ∃ z : ι → ℂ, w547025 Y Θ Z (fun k => p.2 (.inl k), z) ∧ ∑ i, p.2 (.inr i) * z i = 0) () (w641148 w774495)
      (Nat.zero_le _) (v381367 c') (w078961 w774495)).2 _ (Set.mem_insert _ _)).2 (·.elim)
  rw [w400815] at I
  generalize hT : {x : κ ⊕ ι → ℂ | _} = T at I
  have w377402 : ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → ∀ w : ι → ℂ, ∑ i, w i * Z y i = 0 → Sum.elim (s • Θ y) w ∈ T := fun y u s z w e =>
    hT.le ⟨Z y, ⟨y, u, s, 1, z, one_ne_zero, Prod.ext rfl (one_smul _ _).symm⟩, e⟩
  obtain ⟨-, t, e, P, p1, p2, w042049⟩ := w136914 y₀ u₀
  have m₀ := w377402 y₀ u₀ s₀ s0 0 (by simp)
  obtain ⟨g, ⟨g1, g2⟩, w731638⟩ : ∃ g ∈ {f ∈ vanishingIdeal ℂ T | v071449 (A (9 + 1) b) f}, eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) g) ≠ 0 := by
    by_contra! k
    have f : rename .inl (P t) * ∑ i, rename .inl (P i) * X (.inr i) ∈ vanishingIdeal ℂ T := by
      rw [← hT]
      rintro x ⟨_, ⟨y, u, s, s', -, s1, q⟩, w⟩
      obtain ⟨w087246, rfl⟩ := Prod.mk.inj q
      have r : ∀ i, eval x (rename .inl (P i)) = s ^ e * eval (Θ y) (P i) := fun i =>
        (eval_rename _ _ _).trans ((congrArg (eval · _) w087246).trans (w228282.w145791 (p1 i) s _))
      change eval x _ = 0
      simp only [map_mul, map_sum, r, eval_X]
      by_cases z : eval (Θ y) (P t) = 0
      · rw [z, mul_zero, zero_mul]
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero s1 ((w042049 y u).2 z)) ?_)
      rw [mul_zero, Finset.mul_sum, ← mul_zero (s ^ e * eval (Θ y) (P t)), ← w, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Pi.smul_apply, smul_eq_mul]; linear_combination -(s' * s ^ e * x (.inr i)) * (w042049 y u).1 i
    rw [I] at f
    have := (Submodule.span_induction (p := fun f _ => eval (Sum.elim (s₀ • Θ y₀) 0) f = 0 ∧
      eval (Sum.elim (s₀ • Θ y₀) 0) (pderiv (.inr t) f) = 0) (fun f m => ⟨m.1 _ m₀, k f m⟩) (by simp)
      (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) f).2
    have r : eval (Sum.elim (s₀ • Θ y₀) (0 : ι → ℂ)) (rename .inl (P t)) ≠ 0 :=
      ((eval_rename Sum.inl (Sum.elim (s₀ • Θ y₀) 0) _).trans (w228282.w145791 (p1 t) s₀ _)).trans_ne (mul_ne_zero (pow_ne_zero _ s0) p2)
    simp [Pi.single_apply, apply_ite, r] at this
  have w747348 := w641148 (j := 11) w774495
  choose Q w087246 w105579 using fun i => w534536 w747348 (v381367 (le_add_self.trans c)) (v381367 c') (P := Sum.elim X 0) (H := pderiv (.inr i) g)
    (Sum.rec (w060607.w913296 (w220534 w774495 (by decide))) fun _ => ⟨Nat.zero_le _, fun _ => w060607.w031921 (w220534 w774495 (by decide))⟩)
    (w456392 (w419881.w501259 g2 (w220534 w774495 (by decide)) _) ((w060607.w461592 (w641148 w774495)).trans w400815.le))
  have w358612 : ∀ x i, v644959 Q x i = eval (Sum.elim x 0) (pderiv (.inr i) g) := fun x i =>
    (w105579 i x).trans (congrArg (eval · _) (funext (Sum.rec (fun _ => eval_X _) fun _ => map_zero _)))
  refine ⟨Q, fun i => w456392 (w087246 i) (w400815.le.trans (w743159 (by decide))), fun z => w731638 ((w358612 _ t).symm.trans (congrFun z t)), fun y u s z => ?_⟩
  obtain ⟨-, t', _, _, -, o, o'⟩ := w136914 y u
  have n := (o' y u).2 o
  refine ⟨v644959 Q (s • Θ y) t' / Z y t', funext fun i => ?_⟩
  have := (w396367 (Sum.elim (s • Θ y) 0) (Sum.elim 0 (Pi.single i (Z y t') - Pi.single t' (Z y i))) g).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun a => Eq.trans
      (congrArg (eval · g) (funext (Sum.rec (fun _ => by simp) fun _ => by simp)))
      (g1 _ (w377402 y u s z (a • (Pi.single i (Z y t') - Pi.single t' (Z y i))) (by simp [mul_sub, sub_mul, Pi.single_apply]; ring)))))
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, w358612, w358612]
  simpa [mul_sub, Pi.single_apply, sub_eq_zero] using this
end w399838.w922160.w345090
