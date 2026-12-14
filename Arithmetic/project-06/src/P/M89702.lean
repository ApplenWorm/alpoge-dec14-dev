module
public import P.M93375
public import P.M43155
public import P.M53456
public import P.M11507

@[expose] public section

open w387988 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace w461327.H
variable {P Q R : w196953} {σ ρ : ℂ ≃+* ℂ} {N : ℕ} {M M' : w892617 N} {O : ValuationSubring ℂ}

theorem w004220 (P : w196953) : P.u ≠ 0 := fun z => w803799 P.τ (by rw [← P.w739387, z]; simp)
theorem v638593 (P : w196953) : w949631 P.τ = P.c₄ ^ 3 := by
  rw [w196953.c₄, div_pow, ← pow_mul, P.w739387, w190058, w717956, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (by simp), w949631]
theorem w603573 (P : w196953) : w949631 P.τ - 1728 = P.c₆ ^ 2 := by
  have := w803799 P.τ
  rw [v638593, w196953.c₄, w196953.c₆, div_pow, div_pow, ← pow_mul, ← pow_mul, P.w739387, div_sub' this]
  congr 1; rw [w062041]; ring
theorem w185914 (τ : ℍ) : ∃ P : w196953, P.τ = τ :=
  (IsAlgClosed.exists_pow_nat_eq (w062041 τ) (n := 6) (by norm_num)).elim fun u h => ⟨⟨τ, u, h⟩, rfl⟩

theorem w317189 (g : SL(2, ℤ)) (P : w196953) : ∃ Q : w196953, Q.τ = g • P.τ ∧ ∀ N, 1 < N → v667774 (.refl ℂ) P Q N (v040221 N g.1) := by
  have d : (g.1 1 0 : ℂ) * P.τ + g.1 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero g P.τ
  have a : w235363 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 4 * w235363 P.τ := by
    have : ModularForm.E₄ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [w190058, w190058, this, mul_left_comm]; simp [denom, zpow_ofNat]
  have b : w325411 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 6 * w325411 P.τ := by
    have : ModularForm.E₆ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [w491752, w491752, this, mul_left_comm]; simp [denom, zpow_ofNat]
  refine ⟨⟨g • P.τ, ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 2 * P.u, by
    rw [mul_pow, P.w739387, w062041, w062041, a, b]; ring⟩, rfl, fun N h => ⟨?_, ?_, by simp [w019863], fun v _ => ?_⟩⟩
  · simp only [w196953.c₄, a, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · simp only [w196953.c₆, b, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · have := Fact.mk h
    simp only [w196953.x, v752461.w460028 N g, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]

theorem w427085 (h : w192991 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have a : Nat.card {g : SL(2, ℤ) // g • P.τ = P.τ} ≤ 2 := (Set.ncard_le_ncard (s := {g | g • P.τ = P.τ})
    (t := {1, -1}) fun g k => by
      obtain ⟨n, e⟩ := h g.1 (by have := w919259 g P.τ; rwa [k] at this)
      have := g.2
      rw [e, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at this
      rcases this with rfl | rfl
      exacts [.inl (Subtype.ext (by simpa using e)), .inr (Subtype.ext (by simpa using e))]).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rw [w155931] at a
  exact ⟨fun z => by simp [v638593, z] at a, fun z => by
    have := w603573 P
    rw [z, zero_pow two_ne_zero, sub_eq_zero] at this
    simp [this] at a⟩

theorem w019407 (h : w192991 P.τ) (e : Q.τ = P.τ) (a : Q.c₄ = P.c₄) (b : Q.c₆ = P.c₆) : Q = P := by
  obtain ⟨c, d⟩ := w427085 h
  have := w004220 P
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  simp only [w196953.c₄, w196953.c₆, div_eq_mul_inv] at a b c d
  rw [mul_right_inj' (left_ne_zero_of_mul c), _root_.inv_inj] at a
  rw [mul_right_inj' (left_ne_zero_of_mul d), _root_.inv_inj, pow_succ, a, pow_succ _ 2,
    mul_right_inj' (pow_ne_zero _ this)] at b
  subst b; rfl

theorem w479722 (h : IsUnit M.det) {a} (ha : a ≠ 0) : M *ᵥ a ≠ 0 := fun z => ha (by
  rw [← one_mulVec a, ← nonsing_inv_mul _ h, ← mulVec_mulVec, z, mulVec_zero])

theorem w063407 (h : v667774 σ P Q N M) (k : v667774 ρ Q R N M') : v667774 (σ.trans ρ) P R N (M' * M) :=
  ⟨(congrArg ρ h.1).trans k.1, (congrArg ρ h.2.1).trans k.2.1, det_mul M' M ▸ k.2.2.1.mul h.2.2.1, fun a ha =>
    (congrArg ρ (h.2.2.2 a ha)).trans ((k.2.2.2 _ (w479722 h.2.2.1 ha)).trans (by rw [mulVec_mulVec]))⟩

theorem w269385 (h : v667774 σ P Q N M) : v667774 σ.symm Q P N M⁻¹ :=
  have u := isUnit_nonsing_inv_det _ h.2.2.1
  ⟨σ.symm_apply_eq.2 h.1.symm, σ.symm_apply_eq.2 h.2.1.symm, u, fun a ha => σ.symm_apply_eq.2 (by
    rw [h.2.2.2 _ (w479722 u ha), mulVec_mulVec, mul_nonsing_inv _ h.2.2.1, one_mulVec])⟩

theorem w102934 (h : v667774 σ P Q N M) : σ (w949631 P.τ) = w949631 Q.τ := by rw [v638593, v638593, map_pow, h.1]

theorem w086712 (h : 1 < N) (P : w196953) (a) : P.x N (-a) = P.x N a := by
  have := Fact.mk h
  have := v752461.w460028 N (-1) a P.τ
  rw [ModularGroup.SL_neg_smul, one_smul] at this
  simp [Matrix.map_neg, neg_mulVec] at this
  rw [w196953.x, w196953.x, this]

theorem pm (h : ∀ a, a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  have k : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := fun a => by
    by_cases z : a = 0
    exacts [.inl (by simp [z]), h a z]
  by_contra! n
  obtain ⟨a, ha⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.2)
  rw [neg_mulVec] at hb
  rcases k (a + b) with e | e <;> rw [mulVec_add, mulVec_add] at e
  · exact ha (by rwa [(k b).resolve_right hb, add_left_inj] at e)
  · exact hb (by rwa [(k a).resolve_left ha, neg_add, add_right_inj] at e)

theorem w732955 (S : v405171) (n : 1 < N) (h : v667774 σ P Q N M) (k : v667774 σ P Q N M') : M = M' ∨ M = -M' :=
  pm fun a ha => (S ⊤ N Q n trivial trivial _ (w479722 h.2.2.1 ha)).2 _ (w479722 k.2.2.1 ha) (by
    rw [← h.2.2.2 a ha, ← k.2.2.2 a ha, sub_self]; exact zero_mem _)

theorem w048198 {p : ℕ} [Fact p.Prime] {φ A : w892617 p} (S : v405171) (cm : w192991 P.τ) (h : w847327 σ P.τ φ)
    (k : v667774 σ P P p A) : w536022 φ A := by
  obtain ⟨P₁, P₂, B, c, e1, e2, r, e⟩ := h
  have := w004220 P
  have := w004220 P₁
  have : v667774 σ P ⟨P₂.τ, P₂.u * σ (P.u / P₁.u), by
      rw [mul_pow, ← map_pow, div_pow, P.w739387, P₁.w739387, e1, div_self (w803799 _), map_one, mul_one,
        P₂.w739387]⟩ p B := by
    simp only [v667774, w196953.c₄, w196953.c₆, w196953.x, mul_pow, ← div_div, e1] at r ⊢
    refine ⟨?_, ?_, r.2.2.1, fun a ha => ?_⟩
    · rw [← r.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.2.2 a ha, ← map_div₀]; congr 1; field_simp
  rw [w019407 cm (by exact e2) (this.1.symm.trans k.1) (this.2.1.symm.trans k.2.1)] at this
  rcases w732955 S (Fact.out : p.Prime).one_lt k this with rfl | rfl
  exacts [⟨c, e⟩, ⟨c, by simp [e]⟩]

theorem w313782 {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {M : w892617 (p * q)} (h : v667774 σ P Q _ M) :
    v667774 σ P Q p (M.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p * q) := ⟨(mul_pos hp hq).ne'⟩
  have v : ∀ z : ZMod (p * q), (z * q).val = (ZMod.castHom (dvd_mul_right p q) (ZMod p) z).val * q := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_right]
  have x : ∀ (P : w196953) (a : Fin 2 → ZMod (p * q)),
      P.x p (ZMod.castHom (dvd_mul_right p q) (ZMod p) ∘ a) = P.x _ ((q : ZMod (p * q)) • a) := fun P a => by
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    simp only [w196953.x, w102959, w030968, Pi.smul_apply, smul_eq_mul, mul_comm (q : ZMod (p * q)), v,
      Function.comp_apply]
    congr 2; push_cast; field_simp
  refine ⟨h.1, h.2.1, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.2.2.1.map _, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := (ZMod.castHom_surjective (dvd_mul_right p q)).comp_left a
  rw [show ∀ f : ZMod (p * q) →+* ZMod p, M.map f *ᵥ (f ∘ a) = f ∘ (M *ᵥ a) from fun f =>
    funext fun i => (RingHom.map_mulVec f M a i).symm, x, x, h.2.2.2 _ fun z => ha (funext fun i => ?_), mulVec_smul]
  have := v (a i)
  rw [mul_comm (a i), show q * a i = 0 from congrFun z i] at this
  simpa [hq.ne'] using this

theorem w222806 {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem w438708 {a b : ℂ} (h : a * b ∈ O.nonunits) : a ∈ O.nonunits ∨ b ∈ O.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff, map_mul] at h ⊢
  by_contra! n
  exact h.not_ge (one_le_mul n.1 n.2)

theorem w233758 {z : ℂ} {n : ℕ} (hn : (n : ℂ)⁻¹ ∈ O) (n0 : n ≠ 0) (h : z ^ n = 1) (k : z - 1 ∈ O.nonunits) : z = 1 := by
  by_contra e
  have w226452 : z ∈ O := by simpa using add_mem (O.nonunits_subset k) O.one_mem
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 e)
  have := w222806 hn (sum_mem (S := O.nonunits) (t := Finset.range n) (f := fun i => z ^ i - 1) fun i _ =>
    geom_sum_mul z i ▸ w222806 (sum_mem fun _ _ => pow_mem w226452 _) k)
  simp [s, n0, ValuationSubring.mem_nonunits_iff] at this

def w316979 (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (P : w196953) (N : ℕ) : Prop :=
  ∀ a, a ≠ 0 → σ (P.x N a) - P.x N a ∈ O.nonunits

theorem w118672 (S : v405171) (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) (c : P.c₄ ∈ O) (e : Q.τ = P.τ) (h : v667774 σ P Q N M)
    (i : w316979 O σ P N) : (M ^ 6 = 1 ∨ M ^ 6 = -1) ∧ (Q = P ↔ M = 1 ∨ M = -1) := by
  have := Fact.mk n
  have u := w004220 P
  have z : (Q.u / P.u) ^ 6 = 1 := by rw [div_pow, Q.w739387, P.w739387, e, div_self (w803799 _)]
  have w226452 : Q.u / P.u ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le (n := 6) (by norm_num)).1
    (by rw [← map_pow, z, map_one])).le
  have k : ∀ a, a ≠ 0 → P.x N (M *ᵥ a) - Q.u / P.u * P.x N a ∈ O.nonunits := fun a ha => by
    have := w004220 Q
    convert w222806 w226452 (i a ha) using 1
    rw [h.2.2.2 a ha]; simp only [w196953.x, e]; field_simp
  have d : ∀ m, IsUnit (M ^ m).det := fun m => det_pow M m ▸ h.2.2.1.pow m
  have w : ∀ m a, a ≠ 0 → P.x N ((M ^ m) *ᵥ a) - (Q.u / P.u) ^ m * P.x N a ∈ O.nonunits := fun m a ha => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (k _ (w479722 (d m) ha)) (w222806 w226452 ih) using 1
      rw [mulVec_mulVec, pow_succ']; ring
  have f : ∀ m, (Q.u / P.u) ^ m = 1 → M ^ m = 1 ∨ M ^ m = -1 := fun m r => pm fun a ha => by
    simpa using (S O N P n o c _ (w479722 (d m) ha)).2 a ha (by simpa [r] using w m a ha)
  refine ⟨f 6 z, fun r => by simpa using f 1 (by simp [r, u]), fun r => ?_⟩
  have t : ∀ a, P.x N (M *ᵥ a) = P.x N a := fun a => by rcases r with r | r <;> simp [r, neg_mulVec, w086712 n]
  have a0 : (![1, 0] : Fin 2 → ZMod N) ≠ 0 := by simp
  have a1 : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := by simp
  have : Q.u / P.u = 1 := w233758 (n := 6) (by
    convert mul_mem o (natCast_mem O N) using 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; simp) (by norm_num) z ((w438708 (b := P.x N ![1, 0] - P.x N ![0, 1]) (by
      convert sub_mem (k _ a1) (k _ a0) using 1
      rw [t, t]; ring)).resolve_right fun m => by simpa using (S O N P n o c _ a0).2 _ a1 m)
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  obtain rfl : v = P.u := (div_eq_one_iff_eq u).1 this
  rfl

end w461327.H
