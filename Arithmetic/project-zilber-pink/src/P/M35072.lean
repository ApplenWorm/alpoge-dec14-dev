import P.M05561
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : v574918 l} {S : Set (Fin l → ℤ)} {g g' M : w427199 n R} {y d : w295602 n R} {w w' : w189449 l}

theorem Std.w351015 (σ : Std H) (Λ ρ ν) : ∃ ω ∈ w104045 H Λ, ∀ v, v010796 H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, w382937⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ w104045 H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.w026641 h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.w672810 p.v164908
  have := w382937 _ ⟨_, mul_mem h (w452039 c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, w224420, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.w628307 ρ; have := mul_pos c.v585129 p.2.2; omega)).1 this
theorem Std.w973791 (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.w605435 (σ : Std H) (hy : y ∈ w617979 H R {0}) : ∃ t, ad H.L R y = v201174 H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (w880445 hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.v957874 (y := Pi.single i 1) (w127874 (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [w689330, v201174, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem w847576 (δ : w112899 H R) (hm : w954675 H.L g) (e : g * g' = 1) (h : v174850 H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  v011509.w838960 (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => w202949 (δ.tor ((hm.mul (v011509.w713257 u)).mul (hm.v308409 e))
      ((q _ _).trans (by rw [v011509.w798973, mul_one, e])) (fun a b f => (h.mul (v011509.w115973 (v011509.w954821 u))).mul (h.v308409 e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact w808477 (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem w405489 (h : M - diagonal d ∈ w681938 H R (w912200 ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ w681938 H R (w912200 ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (w680974 ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (w680974 ih (w310763 (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (w680974 (diagonal_pow d k ▸ w310763 (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem w512409 (h : M ∈ w681938 H R (w912200 ρ)) : IsNilpotent M := by
  have h0 : M ∈ w681938 H R (v836415 Set.univ ρ 0) := w005267 h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ w681938 H R (v836415 Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact w159407 (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem w874805 (r : w682062 H ⊤ ρ) (hy : y ∈ w617979 H R (w915899 ρ)) : ∃ h ∈ w617979 H R {0}, y - h ∈ w617979 H R (w912200 ρ) := by
  obtain ⟨v, a, b, c⟩ := w376211 (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem w161820.w892101 [IsReduced R] (γ : w161820 H R) (r : w682062 H ⊤ ρ) (hy : y ∈ w617979 H R (w915899 ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ w617979 H R (w912200 ρ) := by
  obtain ⟨v, a, b⟩ := w874805 r hy
  obtain ⟨k, hk⟩ := h
  have := w257354 b
  rw [w550753, w880445 a] at this
  rwa [γ.inj ((w880445 a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using w405489 this k s s (by simp [w912200])⟩))), sub_zero] at b
theorem w161820.w001271 [IsReduced R] (γ : w161820 H R) (hy : y ∈ w617979 H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((w880445 hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [w880445 hy, diagonal_pow] using congrFun₂ hk s s))))
theorem w161820.w775305 (γ : w161820 H R) (h : ∀ a, -H.wt a ∉ S → (w581521.w825663 H.L R *ᵥ y) a = 0) : y ∈ w617979 H R S := by
  obtain ⟨v, v1, v2, -⟩ := w376211 (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.w825663) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => w392221 v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, w392221 v1 f, h a f, sub_zero]
theorem w786746 (hm : w954675 H.L g) (e : g * g' = 1) (v y : w295602 n R) : (g *ᵥ v) ⬝ᵥ w825663 H.L R *ᵥ y = v ⬝ᵥ w825663 H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.w825663 e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem w513018 (hm : w954675 H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def w141995 : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem w427502 : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → w141995 H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      w841299 u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : w427199 n k}
theorem w161820.w616245 (γ : w161820 H k) {W : Submodule k (w295602 n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ w581521.w825663 H.L k *ᵥ v = 0) → y ⬝ᵥ w581521.w825663 H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, w573381⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.w825663) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ w581521.w825663 H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [w573381, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem w753623.w589342 (γ : w753623 H k) (μ : w141995 H k) (hm : w954675 H.L g) (e : g * g' = 1) (p : g' ∈ w646443 H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.w739279.base.1
  choose f hf using fun j => v011509.w463425 e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.v668078 (w390409 (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.w739279.w605435 (p y fun _ => γ.v928440 (hy ▸ w512823 _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, v201174, v201174, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem w753623.v454453 (γ : w753623 H k) (μ : w141995 H k) (hm : w954675 H.L g) (e : g * g' = 1) (p : g ∈ w646443 H k {0}) (p' : g' ∈ w646443 H k {0}) : ∃ w, v174850 H w g := by
  obtain ⟨V, h⟩ := γ.w589342 μ hm e p'
  obtain ⟨V', h'⟩ := γ.w589342 μ (hm.v308409 e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.w739279.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem w161820.w507279 (γ : w161820 H k) (r : w682062 H ⊤ ρ) {Q P : Submodule k (w295602 n k)} (w110838 : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ w581521.w825663 H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ w617979 H k {0}) : ∃ y, y - h ∈ w617979 H k (w912200 ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ w617979 H k (w912200 ρ), w ⬝ᵥ w581521.w825663 H.L k *ᵥ v = 0) → v ∈ w617979 H k (w915899 ρ) := fun v a => γ.w775305 fun b c => by
    simpa using a _ (w127874 (b := b) (by simpa [w915899, w912200] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.w616245 (y := h) (W := w617979 H k (w912200 ρ) ⊔ w617979 H k (w915899 ρ) ⊓ P) fun v w573381 => by
      obtain ⟨p, p1, q, w087246, rfl⟩ := Submodule.mem_sup.1 (γ.w616245 (y := v) (W := w617979 H k (w912200 ρ) ⊔ Q)
        fun t ht => (w198395 _ _).trans (w573381 t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ w617979 H k (w915899 ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.w892101 r ((add_mem_cancel_left p2).1
        (o _ fun w a => w573381 w (Submodule.mem_sup_left a))) (w110838 q w087246))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (w392221 this (by simp [c, w912200])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem w161820.v467792 (γ : w161820 H k) (r : w682062 H ⊤ ρ) (hm : w954675 H.L g) (e : g * g' = 1) {h} (h0 : h ∈ w617979 H k {0}) :
    ∃ y, y - h ∈ w617979 H k (w912200 ρ) ∧ g' *ᵥ y ∈ w617979 H k (w915899 ρ) :=
  γ.w507279 r (Q := (w617979 H k (w912200 ρ)).map g.mulVecLin) (P := (w617979 H k (w915899 ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact w513018 hm e (w512409 (w257354 a))) (fun v a => γ.w775305 fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (w786746 hm e _ v).symm.trans (a _ ⟨_, w127874 (b := b) (by simpa [w915899, w912200] using c), rfl⟩)) h0
theorem w753623.w826318 (γ : w753623 H k) (μ : w141995 H k) (r : w682062 H ⊤ ρ) (hm : w954675 H.L g) (e : g * g' = 1) (p : g' ∈ w646443 H k Λ)
    (p' : g' ∈ w646443 H k (Λ : Set _)ᶜ) : ∃ u ∈ w938593 H Λ ⊤ ρ, ∃ u' ∈ w938593 H Λ ⊤ ρ, ∃ w, v174850 H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.v675756
  obtain ⟨w253539, x1, w838305⟩ := γ.v467792 r hm e h0
  obtain ⟨y, w862646, w023185, -⟩ := w376211 (H := H) Λ w253539
  have z0 : ∀ {h : w295602 n k}, h ∈ w617979 H k {0} → h ∈ w617979 H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have w822701 := p y w862646
  have y2 : g' *ᵥ y ∈ w617979 H k (w915899 ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y w253539, mulVec_add, Pi.add_apply, w838305 a f, p' _ w023185 a (not_not.2 t), add_zero]) (w822701 a)
  obtain ⟨u, u1, w780697⟩ := γ.w358394 (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (w123341 f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y w253539, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, w023185 a (not_not.2 t), add_zero]) (sub_mem w862646 (z0 h0) a)
  obtain ⟨u', w991243, u4, w801816⟩ := γ.w340419 u1
  have m1 := (γ.w171840.1 u1).1.mul hm
  have e1 := v011509.w962140 u4 e
  have w501625 : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, w780697]
  generalize g' *ᵥ y = y at y2 w501625 w822701
  obtain ⟨h', a1, a2⟩ := w874805 r y2
  obtain ⟨t, ht⟩ := γ.w739279.w605435 a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ w617979 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ w617979 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      w294660 (w257354 y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have w617143 := m1.w059037 y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, w501625, hd] at w617143
        have w020316 : (u * g) *ᵥ v.1 ∈ w617979 H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun w617143 b).symm)
        have w209388 := γ.w001271 w020316 (w513018 m1 e1 (w512409 (ρ := ρ) (w257354 fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, w209388, mulVec_zero]; rfl)) ⟨_, w127874 (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := w294660 (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (w257354 a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [w550753, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, v201174, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.w358394 (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem w822701 (z0 a1) a)
  obtain ⟨v', v3, w490815, w269817⟩ := γ.w340419 v1
  have w066881 := m1.mul (γ.w171840.1 v3).1
  have e2 := v011509.w962140 e1 w269817
  have q := w066881 h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, w269817, mul_one, w501625, v2, ht, hd, v201174] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.w739279.w605435 h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.v454453 μ w066881 e2 (w992252.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (w992252.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.w739279.w672810 p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.v480196, dotProduct] using d2 j (by simpa [c.v480196] using z)) (d2 a)
theorem w753623.w362006 (γ : w753623 H k) (δ : w112899 H k) (hg : g ∈ G H Λ ⊤) (h : v174850 H w g) : v676901 w ∈ w104045 H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.w530282 (v011509.w546576 γ.w739279) (v011509.w546576 γ.w739279) hg
  obtain ⟨v, v1, -, v2⟩ := γ.w340419 a
  obtain rfl := δ.w118672 (γ.w484050 hg).1 (by simpa only [map_zero] using h.w133764 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.w739279.w973791 (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := v011509.w463425 (γ.w086024 hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end w581521.w476069
