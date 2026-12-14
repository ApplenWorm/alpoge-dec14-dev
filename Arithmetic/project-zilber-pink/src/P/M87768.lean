import P.M34535

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418
open L (w605519 w691207 w506176 w932100)
namespace w778853
variable {D : w063846} {C : D.v410370} {d M N n : ℕ} {α β β' : w427199 D.n ℚ} {σ : ℂ ≃+* ℂ} {y y' x x' : w295602 D.n ℝ} {u v : ℕ → w427199 D.n ℤ}
def r (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
def w830936 (N : ℕ) (a : w295602 n ℤ) : w295602 n (ZMod N) := fun i => a i
theorem w014140 {A B : w427199 n ℤ} : w217210 N A B ↔ r N A = r N B :=
  (forall₂_congr fun _ _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans Matrix.ext_iff
theorem w561913 {a b : w295602 n ℤ} : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ w830936 N a = w830936 N b :=
  (forall_congr' fun _ => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans eq_comm).trans funext_iff.symm
theorem w498572 (A : w427199 n ℤ) (a : w295602 n ℤ) : w830936 N (A *ᵥ a) = r N A *ᵥ w830936 N a := funext fun i => (Int.castRingHom _).map_mulVec A a i
theorem w140388 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h (a.natAbs + 1) (Nat.succ_pos _)) (by rw [Int.natAbs_natCast]; omega)
theorem w899560 {A B : w427199 n ℤ} (h : ∀ N, 0 < N → r N A = r N B) : A = B :=
  Matrix.ext fun i j => sub_eq_zero.1 (w140388 fun N p => w014140.2 (h N p) i j)
theorem v308409 (m : C.w180751 σ y y' u) : ∃ u', C.w180751 σ.symm y' y u' ∧ ∀ N, 0 < N → r N (u' N) * r N (u N) = 1 ∧ r N (u N) * r N (u' N) = 1 :=
  (C.inv _ _ _ _ m).imp fun _ h => ⟨h.1, fun N p => by
    have := w014140.1 (h.2 N p)
    rw [map_mul, map_one] at this
    exact ⟨this, mul_eq_one_comm.1 this⟩⟩
theorem w573817 (m : C.w180751 σ y y' u) (p : 0 < N) {A B : w427199 D.n (ZMod N)} (h : A * r N (u N) = B * r N (u N)) : A = B := by
  obtain ⟨u', -, i⟩ := v308409 m
  rw [← mul_one A, ← (i N p).2, ← mul_assoc, h, mul_assoc, (i N p).2, mul_one]
theorem v105279 {τ} (m : C.w180751 σ y y' u) (m' : C.w180751 τ x x' v) (p : 0 < N) (l : M ∣ N) (c : w217210 N (u N) (v N)) : w217210 M (u M) (v M) :=
  w917721 (w668018 m p l) (w917721 (w825642 l c) (w125699 (w668018 m' p l)))
theorem v629579 {e : ℕ} {A A₀ : w427199 D.n ℤ} (a : w277309 A = (d : ℚ) • α) (a₀ : w277309 A₀ = (e : ℚ) • α) : (e : ℤ) • A = (d : ℤ) • A₀ :=
  w096662 (by rw [w284023, w284023, a, a₀, smul_comm])
variable (m : C.w180751 σ y y' u) {A B : w427199 D.n ℤ}
include m
theorem v876836 (l : w502244 u v α β) (a : w277309 A = (d : ℚ) • α) : ∃ B, w277309 B = (d : ℚ) • β := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  obtain ⟨X, h⟩ := w736449.1 (w014140.2 (w573817 m p (A := r e ((d : ℤ) • B₀)) (B := r e 0) (by
    rw [← map_mul, smul_mul_assoc, map_zsmul, ← w014140.1 (l e p), ← map_zsmul, ← mul_smul_comm, ← v629579 a a₀, mul_smul_comm, ← map_mul,
      zero_mul]
    exact w014140.1 (w736449.2 ⟨_, (zero_add _).symm⟩))))
  exact ⟨X, v745273 (K := ℚ) p (by rw [← w284023, ← zero_add ((e : ℤ) • X), ← h, w284023, show w277309 B₀ = _ from b₀, smul_comm])⟩
theorem w576435 (m' : C.w180751 σ x x' v) (l : w502244 u v α β) (a : w277309 A = (d : ℚ) • α) (b : w277309 B = (d : ℚ) • β) (M : ℕ) (q : 0 < M) :
    r M (v M) * r M A = r M B * r M (u M) := by
  obtain ⟨e, A₀, B₀, p, a₀, b₀, l⟩ := l
  have t := mul_pos q p
  have k : w217210 (M * e) ((e : ℤ) • (v (M * e) * A)) ((e : ℤ) • (B * u (M * e))) := w014140.2 (by
    rw [← mul_smul_comm, ← smul_mul_assoc, v629579 a a₀, v629579 b b₀, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, w014140.1 (l _ t)])
  rw [w014140.1 (w668018 m t (dvd_mul_right M e)), w014140.1 (w668018 m' t (dvd_mul_right M e)), ← map_mul, ← map_mul]
  refine w014140.1 fun i j => Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 p.ne') ?_
  have := k i j
  rwa [← smul_sub, Nat.cast_mul, mul_comm] at this
theorem w202733 (fn : w365847) (h : w940399 D D d α) (m' : C.w180751 σ (v159054 α y) x' v) : ∃ β, w940399 D D d β ∧ w502244 u v α β ∧ x' = v159054 β y' := by
  obtain ⟨p, -, -, hi, ⟨A, a⟩, A', a'⟩ := w991203.1 h
  obtain ⟨β, w747348, l, e⟩ := fn D D C C σ α y y' x' u v h.2.1 m m'
  obtain ⟨β', w583709, l', -⟩ := fn D D C C σ α⁻¹ _ x' y' v u hi m' (show C.w180751 σ (v159054 α⁻¹ (v159054 α y)) y' u by rwa [← w354353, w840396 h, w221738])
  obtain ⟨B, b⟩ := v876836 m l a
  obtain ⟨B', b'⟩ := v876836 m' l' a'
  have k : A' * A = (d : ℤ) • (d : ℤ) • 1 := w096662 (by rw [w418333, w284023, w284023, a, a', smul_mul_assoc, mul_smul_comm, w840396 h, w086039])
  have i : β' * β = 1 := v745273 (K := ℚ) p (v745273 (K := ℚ) p (by
    rw [← mul_smul_comm, ← smul_mul_assoc, ← b, ← b', ← w418333, ← w086039, ← w284023, ← w284023]
    refine congrArg _ (w899560 fun N q => w573817 m q ?_)
    rw [map_mul, mul_assoc, ← w576435 m m' l a b N q, ← mul_assoc, ← w576435 m' m l' a' b' N q, mul_assoc, ← map_mul, k]
    simp only [map_zsmul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]))
  exact ⟨β, ⟨p, w747348, β', w583709, i, mul_eq_one_comm.1 i, fun i j => ⟨w912447.2 ⟨B, b⟩ i j, w912447.2 ⟨B', b'⟩ j i⟩⟩, l, e⟩
omit m
theorem w115587 (h : w940399 D D d α) {a : w295602 D.n ℚ} (c : ∀ x ∈ D.X, w234091.w776185 D x a) : ∀ x ∈ D.X, w234091.w776185 D x (α *ᵥ a) := fun x m => by
  have e : x = w343542 α *ᵥ v159054 α⁻¹ x := show x = v159054 α (v159054 α⁻¹ x) by rw [← w354353, w518282 h, w221738]
  have k := c _ (w711136 (w991288 h) m)
  rw [w234091.w776185, w605519, w691207, neg_eq_zero] at k ⊢
  rw [e, mulVec_mulVec, ← w932100, ← h.2.1.1, w932100, ← mulVec_mulVec, k, mulVec_zero]
theorem w039097 (c : ℚ) {a : w295602 D.n ℚ} (h : w234091.w776185 D x a) : w234091.w776185 D x (c • a) := by
  rw [w234091.w776185, show w729349 (c • a) = (c : ℝ) • w729349 a from funext fun _ => Rat.cast_mul _ _, mulVec_smul, h, smul_zero]
theorem w680328 (A : w427199 n ℤ) (a : w295602 n ℤ) : w684624 (A *ᵥ a) = w277309 A *ᵥ w684624 a := funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem den {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℚ) : ∃ e : ℕ, 0 < e ∧ ∃ A : Matrix ι κ ℤ, ∀ i j, (A i j : ℚ) = e * a i j :=
  ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, a.num, fun i j => by
    rw [← a.num_div_den i j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 a.den_ne_zero)]⟩
end w778853
open w778853
theorem w754151 (fn : w365847) : w397094 := fun D C σ d α y y' u h m => by
  obtain ⟨A, a⟩ := (w991203.1 h).2.2.2.2.1
  refine ⟨fun _ _ => w202733 m fn h, fun y'' y₁ v β m' l => ?_, fun β A B w M h' a b l w915672 c => ?_⟩
  · obtain ⟨B, b⟩ := v876836 m l a
    have k := w576435 m m' l a b
    refine ⟨fun β' l' => ?_, fun x c => ?_, fun p j M e _ q c c' => ?_, fun A B a b M q => w014140.2 (by
      rw [map_mul, map_mul, w576435 m m' l a b M q])⟩
    · obtain ⟨B', b'⟩ := v876836 m l' a
      exact v745273 (K := ℚ) h.1 (by rw [← b, ← b', w899560 fun N q => w573817 m q ((k N q).symm.trans (w576435 m m' l' a b' N q))])
    · obtain ⟨e, p, X, hx⟩ := den (of fun _ : Unit => x)
      have hx : w684624 (X ()) = (e : ℚ) • x := funext (hx ())
      have : B *ᵥ X () = A *ᵥ X () := funext fun i => sub_eq_zero.1 (w140388 fun N q => w561913.2 ?_ i)
      · refine v745273 (K := ℚ) p (v745273 (K := ℚ) h.1 ?_)
        rw [← mulVec_smul β, ← mulVec_smul α, ← smul_mulVec, ← smul_mulVec, ← hx, ← a, ← b, ← w680328, ← w680328, this]
      have w456038 := w561913.1 (((C.wf _ _ _ _ m).2.2.2.2 N q (X ())).2 fun z t => hx ▸ w039097 e (c z t))
      have w475049 := w561913.1 (((C.wf _ _ _ _ m').2.2.2.2 N q (A *ᵥ X ())).2 fun z t => by
        rw [w680328, a, hx, smul_mulVec, mulVec_smul]
        exact w039097 _ (w039097 _ (w115587 h c z t)))
      rw [← w475049, w498572, w498572, w498572, mulVec_mulVec, k N q, ← mulVec_mulVec, ← w498572 (u N), w456038]
    · have := k M q
      rw [w014140.1 c, w014140.1 c', map_one, one_mul, mul_one] at this
      obtain ⟨X, t⟩ := w736449.1 (w014140.2 this.symm)
      exact ⟨j, X, by rw [← Nat.cast_pow, ← e, smul_sub, ← a, ← b, t, w199386, w284023, add_sub_cancel_left]⟩
  · obtain ⟨x', v, m', -⟩ := w178232 m three_pos dvd_rfl (w711136 h (C.wf _ _ _ _ m).1)
    obtain ⟨β₁, h₁, l₁, rfl⟩ := w202733 m fn h m'
    obtain ⟨B₁, b₁⟩ := v876836 m l₁ a
    obtain ⟨v', mv, i⟩ := v308409 m'
    have t := mul_pos l.1 (pow_pos h.1 2)
    obtain ⟨G, g, cG⟩ := v687809 (M := M) (W := w * v' (M * d ^ 2)) h₁ b b₁ (w014140.2 (w573817 m t (by
      rw [← map_mul, ← w014140.1 c, map_mul, map_mul, map_mul, mul_assoc, ← w576435 m m' l₁ a b₁ _ t, mul_assoc, ← mul_assoc (r _ (v' _)),
        (i _ t).1, one_mul])))
    obtain ⟨γ, w731638, rfl⟩ := w728312 (M := 3) (w138600 h' (w991288 h₁)) g (w917721 (w825642 l.2 cG) (one_mul (1 : w427199 D.n ℤ) ▸ w204442 w915672
      (w917721 (w125699 (w668018 mv t (l.2.mul_right _))) (C.wf _ _ _ _ mv).2.2.1)))
    have e : w277309 γ.1 * β₁ = β := by rw [g, mul_assoc, w840396 h₁, mul_one]
    refine ⟨fun N => γ.1 * v N, ?_, ⟨d, A, B, h.1, a, b, fun N q => w014140.2 ?_⟩, w014140.2 ?_⟩
    · rw [← e, w354353, w149260]
      exact v539314 m' w731638
    · rw [map_mul, map_mul, mul_assoc, w576435 m m' l₁ a b₁ N q, ← mul_assoc, ← map_mul, ← map_mul,
        show γ.1 * B₁ = B from w096662 (by rw [w418333, b₁, b, mul_smul_comm, e])]
    · rw [map_mul, w014140.1 cG, map_mul, ← w014140.1 (w668018 mv t (dvd_mul_right _ _)), mul_assoc, (i M l.1).1, mul_one]
end w581521.w167885
