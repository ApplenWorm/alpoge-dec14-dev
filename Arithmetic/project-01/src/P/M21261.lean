import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w739229
open Matrix

theorem w986759 {G : Type} [AddCommGroup G] (A B : AddSubgroup G) (X : ℕ)
    (h : ∀ g ∈ A, ∃ N, 0 < N ∧ N ≤ X ∧ N • g ∈ B) : ∃ N, 0 < N ∧ N ≤ X ∧ ∀ g ∈ A, N • g ∈ B := by
  let Q := A.map (QuotientAddGroup.mk' B)
  have k : ∀ q : Q, ∃ N, 0 < N ∧ N ≤ X ∧ N • q = 0 := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨N, p, l, m⟩ := h g hg
    refine ⟨N, p, l, Subtype.ext ?_⟩
    have : (QuotientAddGroup.mk' B) (N • g) = 0 := (QuotientAddGroup.eq_zero_iff _).2 m
    rw [map_nsmul] at this
    exact this
  have e : AddMonoid.ExponentExists Q := ⟨X.factorial, X.factorial_pos, fun q => by
    obtain ⟨N, p, l, m⟩ := k q
    obtain ⟨c, hc⟩ := Nat.dvd_factorial p l
    rw [hc, mul_comm, mul_smul, m, smul_zero]⟩
  obtain ⟨q, hq⟩ := AddMonoid.exists_addOrderOf_eq_exponent e
  obtain ⟨N, p, l, m⟩ := k q
  refine ⟨AddMonoid.exponent Q, e.exponent_pos, ?_, fun g hg => ?_⟩
  · rw [← hq]; exact (addOrderOf_le_of_nsmul_eq_zero p m).trans l
  · have := congrArg Subtype.val (AddMonoid.exponent_nsmul_eq_zero (⟨_, g, hg, rfl⟩ : Q))
    have t : (QuotientAddGroup.mk' B) (AddMonoid.exponent Q • g) = 0 := by rw [map_nsmul]; exact this
    exact (QuotientAddGroup.eq_zero_iff _).1 t

theorem w405995 {M : Type} [AddCommGroup M] (U : AddSubgroup M) (sat : ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U)
    (P : ℕ+ → AddSubgroup M) (lift : ∀ n m f, f ∈ P n → (m : ℕ) • f ∈ P (n * m)) (X : ℕ)
    (h : ∀ n, ∀ f ∈ P n, ∃ N, 0 < N ∧ N ≤ X ∧ ∃ c, N • f - (n : ℕ) • c ∈ U) :
    ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n, ∀ f ∈ P n, ∃ c, N • f - (n : ℕ) • c ∈ U := by
  by_contra k
  push Not at k
  choose! n f hf hn using k
  let B : ℕ+ → AddSubgroup M := fun n =>
    { carrier := {f | ∃ c, f - (n : ℕ) • c ∈ U}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨d, hd⟩
        refine ⟨c + d, ?_⟩
        convert U.add_mem hc hd using 1
        rw [smul_add]; abel
      neg_mem' := by
        rintro a ⟨c, hc⟩
        refine ⟨-c, ?_⟩
        convert U.neg_mem hc using 1
        rw [smul_neg]; abel }
  obtain ⟨N, p, l, m⟩ := w986759 (P (∏ N ∈ Finset.range (X + 1), n N)) (B _) X (h _)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem n (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  rw [ht] at m
  obtain ⟨c, hc⟩ := m _ (lift _ t _ (hf N p l))
  refine hn N p l c (sat t _ t.2 ?_)
  convert hc using 1
  rw [smul_sub, smul_comm, PNat.mul_coe, mul_comm, mul_smul]

variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def ev (n : ℕ+) : w603599 →+* ZMod n := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp w603599.subtype

theorem w910622 (n : ℕ+) (f : Matrix κ ι ℤ) (u : Matrix ι ι w603599) (u' : Matrix κ κ w603599) :
    v930430 (ZMod n) f * w293067 n u = w293067 n u' * v930430 (ZMod n) f ↔ ∀ i j, ((v930430 w603599 f * u - u' * v930430 w603599 f) i j).1 n = 0 := by
  have a : v930430 (ZMod n) f = (v930430 w603599 f).map (ev n) := by ext; simp
  have b : v930430 (ZMod n) f * w293067 n u - w293067 n u' * v930430 (ZMod n) f = (v930430 w603599 f * u - u' * v930430 w603599 f).map (ev n) := by
    rw [Matrix.map_sub _ (map_sub (ev n)), Matrix.map_mul, Matrix.map_mul, a]; rfl
  rw [← sub_eq_zero, b, ← Matrix.ext_iff]
  rfl

theorem w669053 {R : Type} [Ring R] (m : ℕ) (a : Matrix κ ι ℤ) : v930430 R (m • a) = m • v930430 R a := by
  ext; simp

theorem w891377 {R : Type} [Ring R] (a : Matrix ι ι ℤ) (b : Matrix ι κ ℤ) (c : Matrix κ ι ℤ) (d : Matrix κ κ ℤ) :
    v930430 R (fromBlocks a b c d) = fromBlocks (v930430 R a) (v930430 R b) (v930430 R c) (v930430 R d) := fromBlocks_map _ _ _ _ _

def v048702 (L : w911996 Γ ι) (L' : w911996 Γ κ) (n : ℕ+) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {f | ∀ s, v930430 (ZMod n) f * w293067 n (L.ρ s) = w293067 n (L'.ρ s) * v930430 (ZMod n) f}
  zero_mem' := by simp [v930430]
  add_mem' h k s := by rw [w170420, Matrix.add_mul, Matrix.mul_add, h s, k s]
  neg_mem' h s := by rw [w896819, Matrix.neg_mul, Matrix.mul_neg, h s]

theorem lift (w512847 : w023956) (L : w911996 Γ ι) (L' : w911996 Γ κ) (n m : ℕ+) (f : Matrix κ ι ℤ) (h : f ∈ v048702 L L' n) :
    (m : ℕ) • f ∈ v048702 L L' (n * m) := fun s => by
  rw [w910622]
  intro i j
  obtain ⟨y, hy⟩ := (w512847.2.2.1 n _).1 ((w910622 n f _ _).1 (h s) i j)
  refine (w512847.2.2.1 (n * m) _).2 ⟨y, ?_⟩
  rw [w669053, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.smul_apply, hy, PNat.mul_coe, mul_comm, mul_smul]

theorem v681293 (L : w911996 Γ ι) {a b : Matrix ι ι ℤ} (h : a ∈ Hom L L ⊤) (k : b ∈ Hom L L ⊤) : a * b ∈ Hom L L ⊤ :=
  ⟨by rw [w099627, Matrix.mul_assoc, k.1, ← Matrix.mul_assoc, h.1, Matrix.mul_assoc], fun s m => by
    rw [w099627, Matrix.mul_assoc, k.2 s m, ← Matrix.mul_assoc, h.2 s m, Matrix.mul_assoc]⟩

theorem w049706 (L : w911996 Γ ι) (L' : w911996 Γ κ) : fromBlocks 1 0 0 0 ∈ Hom (L.v078602 L') (L.v078602 L') ⊤ :=
  ⟨by simp [w891377, w911996.v078602, fromBlocks_multiply, v930430], fun s _ => by
    simp [w891377, w911996.v078602, fromBlocks_multiply, v930430]⟩

theorem w444512 (L : w911996 Γ ι) (L' : w911996 Γ κ) : fromBlocks 0 0 0 1 ∈ Hom (L.v078602 L') (L.v078602 L') ⊤ :=
  ⟨by simp [w891377, w911996.v078602, fromBlocks_multiply, v930430], fun s _ => by
    simp [w891377, w911996.v078602, fromBlocks_multiply, v930430]⟩

theorem w619282 (L : w911996 Γ ι) (L' : w911996 Γ κ) {a : Matrix ι ι ℤ} {b : Matrix ι κ ℤ} {c : Matrix κ ι ℤ}
    {d : Matrix κ κ ℤ} (h : fromBlocks a b c d ∈ Hom (L.v078602 L') (L.v078602 L') ⊤) : c ∈ Hom L L' ⊤ := by
  refine ⟨?_, fun s m => ?_⟩
  · have := h.1
    rw [w891377] at this
    simp only [w911996.v078602, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this.2.2.1
  · have := h.2 s m
    rw [w891377] at this
    simp only [w911996.v078602, fromBlocks_multiply, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, MonoidHom.coe_mk, OneHom.coe_mk] at this
    exact this.2.2.1

def w779923 {n : ℕ+} (φ : Matrix κ ι (ZMod n)) : AddSubgroup (ι ⊕ κ → ZMod n) where
  carrier := {p | p ∘ Sum.inr = φ *ᵥ (p ∘ Sum.inl)}
  zero_mem' := by
    show (0 : κ → ZMod n) = φ *ᵥ 0
    rw [mulVec_zero]
  add_mem' {p q} h k := by
    show p ∘ Sum.inr + q ∘ Sum.inr = φ *ᵥ (p ∘ Sum.inl + q ∘ Sum.inl)
    rw [mulVec_add]; exact congrArg₂ _ h k
  neg_mem' {p} h := by
    show -(p ∘ Sum.inr) = φ *ᵥ (-(p ∘ Sum.inl))
    rw [mulVec_neg]; exact congrArg _ h

theorem w400105 (n : ℕ+) (f : Matrix κ ι ℤ) (v : ι → ℤ) :
    (fun i => ((Sum.elim v (f *ᵥ v) i : ℤ) : ZMod n)) ∈ w779923 (v930430 (ZMod n) f) := by
  show _ = _
  ext i
  simp [mulVec, dotProduct]

theorem v538031 (L : w911996 Γ ι) (L' : w911996 Γ κ) (X : ℕ) (sat : v795985 (Hom L L' ⊤))
    (nd : ∀ y ∈ Hom (L.v078602 L') (L.v078602 L') ⊤, (∀ z ∈ Hom (L.v078602 L') (L.v078602 L') ⊤, (y * z).trace = 0) → y = 0)
    (w691979 : w614323 (L.v078602 L') ⊤ X) (n : ℕ+) (f : Matrix κ ι ℤ) (hf : f ∈ v048702 L L' n) :
    ∃ N, 0 < N ∧ N ≤ X ∧ ∃ c, N • f - (n : ℕ) • c ∈ Hom L L' ⊤ := by
  have st : Stab (L.v078602 L') n (w779923 (v930430 (ZMod n) f)) := by
    intro s p hp
    have e : w293067 n ((L.v078602 L').ρ s) = fromBlocks (w293067 n (L.ρ s)) 0 0 (w293067 n (L'.ρ s)) := by
      ext (i | i) (j | j) <;> rfl
    have hp' : p ∘ Sum.inr = v930430 (ZMod n) f *ᵥ (p ∘ Sum.inl) := hp
    show _ = _
    rw [e, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_mulVec, add_zero, zero_add,
      hp', mulVec_mulVec, mulVec_mulVec, hf s]
  obtain ⟨N, p, l, k⟩ := w691979 n _ st
  obtain ⟨y, hy, w983981, ty⟩ := k ((n : ℕ) • fromBlocks 1 0 f 0) fun m _ =>
    ⟨_, w400105 n f (m ∘ Sum.inl), by
      rw [smul_mulVec, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, add_zero]⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, y = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks y).symm⟩
  have h2 := nd _ (v681293 _ hy (w444512 L L')) fun z hz => by
    have := ty _ (v681293 _ (w444512 L L') hz)
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul] at this
    have e : fromBlocks (1 : Matrix ι ι ℤ) 0 f 0 * fromBlocks (0 : Matrix ι ι ℤ) 0 0 (1 : Matrix κ κ ℤ) = 0 := by
      simp [fromBlocks_multiply]
    rw [e, smul_zero, smul_zero, zero_sub, Matrix.neg_mul, trace_neg, neg_eq_zero] at this
    exact this
  have h1 := nd _ (sub_mem (nsmul_mem (nsmul_mem (w049706 L L') n) N) (v681293 _ (w049706 L L') hy)) fun z hz => by
    have := ty _ (v681293 _ hz (w049706 L L'))
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul] at this
    have e : fromBlocks (1 : Matrix ι ι ℤ) 0 0 (0 : Matrix κ κ ℤ) * fromBlocks (1 : Matrix ι ι ℤ) 0 f 0 =
        fromBlocks (1 : Matrix ι ι ℤ) 0 0 (0 : Matrix κ κ ℤ) := by
      simp [fromBlocks_multiply]
    rw [e] at this
    exact this
  rw [sub_eq_zero] at h1
  rw [← fromBlocks_zero] at h2
  simp only [fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.mul_one, Matrix.one_mul] at h1 h2
  obtain ⟨rfl, -⟩ := h1
  obtain ⟨-, rfl, -, rfl⟩ := h2
  have col : ∀ j : ι, ∃ w : κ → ℤ, ∀ i, c i j = (n : ℕ) * ((N : ℤ) * f i j - (n : ℕ) * w i) := by
    intro j
    obtain ⟨m, hm, em⟩ := w983981 _ (w400105 n f (Pi.single j 1))
    rw [fromBlocks_mulVec, Sum.elim_comp_inl, zero_mulVec, zero_mulVec, add_zero, add_zero, smul_mulVec,
      smul_mulVec, one_mulVec] at em
    have n0 : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.2.ne'
    have m1 : ∀ i, m (Sum.inl i) = N * (Pi.single j 1 : ι → ℤ) i := fun i => by
      have : N • (n : ℕ) • (Pi.single j 1 : ι → ℤ) i = (n : ℕ) • m (Sum.inl i) := congrFun em (Sum.inl i)
      rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at this
      apply mul_left_cancel₀ n0
      linear_combination -this
    have w066881 : ∀ i, c i j = (n : ℕ) * m (Sum.inr i) := fun i => by
      have := congrFun em (Sum.inr i)
      simpa [mulVec_single_one] using this
    have w894543 : ∀ i, ∃ w : ℤ, (N : ℤ) * f i j - m (Sum.inr i) = (n : ℕ) * w := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 ?_
      have : (m (Sum.inr i) : ZMod n) = ∑ t, (f i t : ZMod n) * (m (Sum.inl t) : ZMod n) := congrFun hm i
      rw [Finset.sum_eq_single j (fun t _ ht => by simp [m1, ht]) (by simp), m1] at this
      push_cast
      rw [this]; simp [mul_comm]
    choose w hw using w894543
    exact ⟨w, fun i => by rw [w066881, ← hw]; ring⟩
  choose w hw using col
  refine ⟨N, p, l, of fun i j => w j i, sat n _ n.2 ?_⟩
  convert w619282 L L' hy using 1
  ext i j
  simp [hw]

end w872523.P.w739229

open w872523.P.w739229 Matrix in
theorem w872523.P.w456092 (w512847 : w872523.w023956) (hI : w872523.w733392) (hA : w872523.w243231) : w872523.w000681 := by
  intro Γ ι κ _ _ _ _ _ L L' χ X ⟨E, hE⟩ ⟨E', w745764⟩ w691979
  have I := hI Γ ι κ L L'
  obtain ⟨N, p, l, k⟩ := w405995 (w872523.Hom L L' ⊤) (I.1 ⊤) (v048702 L L') (lift w512847 L L') X
    (v538031 L L' X (I.1 ⊤) (hA _ _ (L.v078602 L') χ _ ⊤ (I.2.2.2.2 χ E E' hE w745764)).2 w691979)
  refine ⟨N, p, l, fun n φ h => ?_⟩
  have e : w872523.v930430 (ZMod n) (φ.map fun x => (x.val : ℤ)) = φ := by ext; simp
  obtain ⟨c, hc⟩ := k n (φ.map fun x => (x.val : ℤ)) fun s => by rw [e]; exact h s
  refine ⟨_, hc, ?_⟩
  ext i j
  simp
