import P.M06471

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.W
open Matrix Module w581521.L
open Lie (Sub)
variable {n : ℕ} {L : w148367 n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : w295602 n ℝ}

variable (L) in
abbrev w855738 (v : w295602 n K) : w943200 n K := LinearMap.ker ((dotProductBilin K K).flip (w825663 L K *ᵥ v))
theorem w304440 (w513829 : J ∈ w715738 L) {v : w295602 n K} (h : ⊤ ≤ w855738 L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (w084195 w513829) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem w198395 (x y : w295602 n K) : x ⬝ᵥ w825663 L K *ᵥ y = y ⬝ᵥ w825663 L K *ᵥ x := by rw [w891079, w891079, trace_mul_comm]

theorem w810068 (w513829 : J ∈ w715738 L) {U : w943200 n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (w295602 n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : w943200 n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, w570428, w074350, w809400⟩, w382937⟩ := (wellFounded_gt (α := w943200 n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := w459507 w570428 w074350
  obtain ⟨o, w802905, w538570⟩ := w373250 (K := K) w513829
  obtain ⟨Q, w087246, w105579⟩ := w354120 L N
  have l1 : N ≤ Q := fun x a => (w105579 x).2 (w570428 x a)
  have w079641 : N ≤ o Q := fun x a => (w802905 _ x).2 fun z b => (w891079 _ _).trans (w961110 (fun k => (w111890 L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact w530081 ((w105579 z).1 b) (fun _ _ => Submodule.mem_top) _ _ (w097356 k x a v c))
  have w166225 : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (w802905 _ _).2 fun w c =>
    neg_eq_zero.1 ((w519622 z w x).symm.trans ((w802905 _ x).1 b _ (w087246 z a w c)))
  have w285968 : Q ⊓ o Q = N := ((le_inf l1 w079641).eq_of_not_lt (w382937 _ ⟨n1.trans (le_inf l1 w079641), fun x a z b =>
    ⟨w087246 x a.1 z b.1, w166225 x a.1 z b.2⟩, fun x a => w701478 w513829 ((w105579 x).1 a.1) fun w c => (w802905 _ x).1 a.2 w ((w105579 w).2 c),
    fun z a x b => ⟨w087246 z ((w105579 z).2 (w809400 z a)) x b.1, w166225 z ((w105579 z).2 (w809400 z a)) x b.2⟩⟩)).symm
  have w924829 : ∀ k, (w111890 L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => w285968.le ⟨(w105579 v).2 fun x b => w605519 v x ▸ neg_mem (c (w097356 k x b v a)),
        w142468 (fun x b => w166225 x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := w090213 w513829 (e N) (fun x a z b => (w802905 _ z).1 (w079641 b) x (l1 a)) fun z c =>
    (w105579 z).1 ((w538570 Q).le ((w802905 _ z).2 fun x a => c x (w924829 m ((e _).trans_le bot_le) a)))
  have w358304 : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ w855738 L y :=
    fun {i j y} d b x a => by
      have := w519622 (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (w087246 h ((w105579 h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (w304440 w513829 (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (w198395 y x).trans ((w802905 _ y).1 (w079641 (up k p c)) x a.1)
        refine w358304 (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => w304440 w513829 (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (w198395 y x).trans (h2.trans_le (iSup₂_le fun j p => w358304 (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => w358304 (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (w605519 z h)).mpr (neg_mem (hQ ((w105579 z).2 (w809400 z a))))))
      (w809400 z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := w142468 w570428 (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (w530081 hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, w097356 k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [w550753, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : w943200 n K}
  (s : Sub L S) (h : w922546 L (v040221 φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | w231743 O z ∧ ∃ c, w873665 c (ad L K z)})
include hQ s h it
theorem w691979 (w684624 : ∀ a ∈ Z, w697109 L a (Z ⊔ S)) {P Q : w943200 n F} (l : Q ≤ P)
    (p : ∀ x ∈ (v040221 φ hs Z ∪ v040221 φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : w295602 n O, m - φ ∘ c ∈ Q ∧ w697109 L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, w382937⟩ := (wellFounded_gt (α := w943200 n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : w295602 n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, w617143, w020316⟩ := h.w637188 l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h w617143
    exact ⟨c, w020316, e⟩⟩
  refine ⟨c, g.1, fun b q => (w605519 _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨w617143, w020316, k, w209388⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : w295602 n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, w020316 i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : w295602 n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t w706241 ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← w608453]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, w617143, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← w608453]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, v511422, d2 x a, w605519 x, show ad L K _ *ᵥ x = 0 from w684624 _ w617143 x (t2 a)]
      simp [w611040]
    · rw [Finset.prod_insert w706241, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (w382937 (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left w617143)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ w447472 L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [w873665, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at w209388
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, w209388, zero_mulVec, smul_zero]

theorem v392561 (w513829 : J ∈ w715738 L) (hU : w922546 L U) (l : S ≤ U) (w684624 : ∀ a ∈ Z, w697109 L a (Z ⊔ U))
    (fx : ∀ a, w697109 L a (Z ⊔ S) → w697109 L a U) : w055914 L O 1 U := w626006 (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, w802905, -⟩ := w373250 (K := F) w513829
  have u := w713472 (φ := φ) (hs := hs) hU.1
  have le : v040221 φ hs S ≤ v040221 φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ v040221 φ hs Z, ∀ b ∈ v040221 φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact w156057 (w684624 _ p _ (Submodule.mem_sup_right q))
  have v := @w691979 _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => w684624 a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ v040221 φ hs U, ∀ b ∈ v040221 φ hs U ⊓ o (v040221 φ hs U), ad L F a *ᵥ b ∈ v040221 φ hs U ⊓ o (v040221 φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (w802905 _ _).2 fun w c =>
      neg_eq_zero.1 ((w519622 a w b).symm.trans ((w802905 _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (w498814.2 r (x := a) p).1
  have r2 := fun a p => w530081 (u a p) (r a p) 1
  have c := w498814.1 (w810068 w513829 (fun a p => r2 a (r1 a p)) (fun a p => w701478 w513829 (u a (r1 a p)) fun w t =>
    (w198395 _ _).trans ((w498814 (V := v040221 φ hs U ⊓ o (v040221 φ hs U)) (Q := w855738 L w)).2 (fun a p b q => (w519622 a b w).trans (neg_eq_zero.2 ((w198395 _ _).trans
      ((w802905 _ b).1 q.2 _ (w605519 a w ▸ neg_mem (t a p)))))) p)) (A := v040221 φ hs Z ∪ v040221 φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ w156057 (fx _ c2 _ t.1)⟩)
  refine w304440 w513829 fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := w855738 L x) le_top (fun b p w _ => (w519622 b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (w802905 _ x).2 fun w t => (w198395 _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ w825663 L O *ᵥ d = 0 := Subtype.ext ((w367697 O.subtype x d).trans (hU.w323419 (Q := w855738 L (O.subtype ∘ d))
    (fun a p b _ => (w519622 a b _).trans (by
      rw [w605519 a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ w855738 L (φ ∘ x) from (w198395 _ _).trans
    ((w367697 φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end w581521.w260135.W
