import P.M76441

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L
variable {D : w063846} (T : w494702 D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : w295602 D.n ℝ} {u u' : ℕ → w427199 D.n ℤ} {N : ℕ}

theorem w641549 {n : ℕ} {A B : w427199 n ℤ} (h : w217210 N (A * B) 1) : w217210 N (B * A) 1 := by
  rw [w014140, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem w303234 {n : ℕ} (γ : w473129 n) (y : w295602 n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by
  rw [v089970, v089970, mulVec_mulVec, (w619373 γ).2, one_mulVec]
theorem w912113 {M : ℕ} (d : N ∣ M) : D.w499190 M ≤ D.w499190 N := Subgroup.closure_mono fun _ h => ⟨h.1, w825642 d h.2⟩
namespace w494702
theorem one' (h : y ∈ D.X) {γ : w473129 D.n} (g : γ ∈ D.w499190 3) : T.w180751 (.refl ℂ) y (v089970 γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => w608540⟩
theorem w894045 (p : 0 < N) (e : w217210 N (u N * u' N) 1) (h : T.w202300 σ u N x x') : T.w202300 σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := w587449 (w608540 (A := v' N)) (w917721 (w587449 c w608540) e)
  have b := w587449 (c' N p) (w608540 (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', w917721 (w125699 a) b⟩
theorem v481252 (m : T.w180751 σ y y' u) {γ : w473129 D.n} (g : γ ∈ D.w499190 3) (m' : T.w180751 σ (v089970 γ y) z u') :
    ∃ β ∈ D.w499190 3, z = v089970 β y' ∧ ∀ N, 0 < N → w217210 N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => w917721 ?_ (w587449 (f N p) w608540)⟩
  have := w587449 (w608540 (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact w125699 this
theorem w299202 (p : 0 < N) (d : 3 ∣ N) (e : w217210 N (u N * u' N) 1) (h : T.w202300 σ u N x x') (h' : T.w202300 σ u N z z')
    (o : z ∈ w059429 (D.w499190 N) {x}) : z' ∈ w059429 (D.w499190 N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.v481252 m (w912113 d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((w229411 D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := w587449 (w917721 (w125699 (w917721 (f N p) (w587449 w608540 c))) (w587449 c' (((w229411 D N).1 γ).1 g).2))
    (w608540 (A := u' N))
  have a' := w587449 (w608540 (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact w917721 (w125699 a') (w917721 a e)
end w494702

theorem v674970 : v132643 := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, w641549 (c N p)⟩⟩, m', fun N p x x' => ⟨T.w894045 p (w641549 (c N p)), T.w894045 p (c N p)⟩⟩,
    fun γ g _ _ => T.v481252 m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.w299202 p d (w641549 (c M p)) h h',
        T.w299202 p d (c M p) (T.w894045 p (w641549 (c M p)) h) (T.w894045 p (w641549 (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [w303234] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, w917721 ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (w917721 (w825642 e b) (w125699 (w.2.2.2.1 N M p e)))⟩

end w581521.w234091
