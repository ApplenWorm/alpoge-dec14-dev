import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.w536022

section
variable {S L : Type} [CommRing S] [Field L] [Algebra S L]
structure w583508 (L : Type) [Field L] [Algebra S L] (𝒟 d : S) {A' : Type} [CommRing A'] (ι : A' →+* S) (N : ℕ) : Prop where
  inj : Function.Injective (algebraMap S L)
  ne : 𝒟 ≠ 0 ∧ d ≠ 0
  w012213 : ∀ x : L, IsIntegral S x → ∃ s, algebraMap S L s = 𝒟 • x
  t1 : ∀ (x b : L) M, IsIntegral S x → IsIntegral S b → x ^ M = d • b → ∃ s, d • algebraMap S L s = 𝒟 • x
  t2 : ∀ x : L, IsIntegral S x → (∀ j, ∃ s, d • algebraMap S L s = 𝒟 • x ^ (j + 1)) → ∃ b M, IsIntegral S b ∧ x ^ (M + 1) = d • b
  w857491 : ∃ m, 𝒟 ∣ d ^ m
  sat : ∀ a ≠ 0, ∀ s, (𝒟 ∣ ι a * s → 𝒟 ∣ s) ∧ (d ∣ ι a * s → d ∣ s)
  rk : ∀ x : Fin (N + 1) → S, ∃ c : Fin (N + 1) → A', c ≠ 0 ∧ 𝒟 ∣ ∑ i, ι (c i) * x i
variable (𝒟 d : S)
def w641319 (O : Subalgebra S L) : Submodule S L where
  carrier := {x | x ∈ O ∧ ∀ y ∈ O, ∃ s, d • algebraMap S L s = 𝒟 • (x * y)}
  add_mem' a b := ⟨add_mem a.1 b.1, fun y m => (a.2 y m).elim fun s e => (b.2 y m).elim fun t f =>
    ⟨s + t, by rw [map_add, smul_add, e, f, add_mul, smul_add]⟩⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => ⟨0, by simp⟩⟩
  smul_mem' c x a := ⟨O.smul_mem a.1 c, fun y m => by rw [smul_mul_assoc, ← mul_smul_comm]; exact a.2 _ (O.smul_mem m c)⟩
def w707904 (I : Submodule S L) : Subalgebra S L where
  carrier := {y | ∀ x ∈ I, y * x ∈ I}
  mul_mem' a b x m := mul_assoc _ _ x ▸ a _ (b x m)
  add_mem' a b x m := add_mul _ _ x ▸ add_mem (a x m) (b x m)
  algebraMap_mem' c x m := Algebra.smul_def c x ▸ I.smul_mem c m
def Or (i : ℕ) : Subalgebra S L := (fun O => w707904 (w641319 𝒟 d O))^[i] ⊥
theorem w572321 (i : ℕ) : (Or 𝒟 d (i + 1) : Subalgebra S L) = w707904 (w641319 𝒟 d (Or 𝒟 d i)) := by
  exact Function.iterate_succ_apply' _ _ _
variable {𝒟 d} {A' : Type} [CommRing A'] {ι : A' →+* S} {N : ℕ} {O : Subalgebra S L}
theorem w364052 : O ≤ w707904 (w641319 𝒟 d O) := by
  exact fun y m x a => ⟨mul_mem m a.1, fun w k => by rw [mul_comm y, mul_assoc]; exact a.2 _ (mul_mem m k)⟩
variable [IsNoetherianRing S] (h : w583508 L 𝒟 d ι N)
include h
omit [IsNoetherianRing S] in
theorem w583508.v989661 : algebraMap S L 𝒟 ≠ 0 := by
  exact (map_ne_zero_iff _ h.inj).2 h.ne.1
theorem w583508.v704198 (l : O ≤ integralClosure S L) : (w641319 𝒟 d O).FG := by
  refine (Submodule.fg_span_singleton (algebraMap S L 𝒟)⁻¹).of_le fun x a => ?_
  obtain ⟨s, e⟩ := h.w012213 x (l a.1)
  exact Submodule.mem_span_singleton.2 ⟨s, by rw [Algebra.smul_def, e, Algebra.smul_def, mul_right_comm, mul_inv_cancel₀ h.v989661, one_mul]⟩
theorem w583508.w094141 (l : O ≤ integralClosure S L) : w707904 (w641319 𝒟 d O) ≤ integralClosure S L := by
  refine fun y m => isIntegral_of_smul_mem_submodule (w641319 𝒟 d O) ((Submodule.ne_bot_iff _).2 ⟨algebraMap S L d, ⟨O.algebraMap_mem d,
    fun y m => (h.w012213 y (l m)).imp fun s e => ?_⟩, (map_ne_zero_iff _ h.inj).2 h.ne.2⟩) (h.v704198 l) y m
  rw [e, ← Algebra.smul_def, smul_comm]
theorem w583508.v063285 (i : ℕ) : Or 𝒟 d i ≤ integralClosure S L := by
  induction i with
  | zero => exact bot_le
  | succ i ih => rw [w572321]; exact h.w094141 ih
theorem w583508.v062926 (l : O ≤ integralClosure S L) (e : w707904 (w641319 𝒟 d O) ≤ O) : integralClosure S L ≤ O := by
  classical
  have nil : ∀ x ∈ w641319 𝒟 d O, ∃ b M, IsIntegral S b ∧ x ^ (M + 1) = d • b := fun x a =>
    h.t2 x (l a.1) fun j => pow_succ' x j ▸ a.2 _ (pow_mem a.1 j)
  intro b₀ m₀
  by_contra n₀
  have key : ∀ t : Finset L, (∀ x ∈ t, x ∈ w641319 𝒟 d O) → ∃ b, IsIntegral S b ∧ b ∉ O ∧ ∀ x ∈ t, b * x ∈ O := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨b₀, m₀, n₀, by simp⟩
    | insert x t _ ih =>
      intro k
      obtain ⟨b, w747348, w583709, w462446⟩ := ih fun y m => k y (Finset.mem_insert_of_mem m)
      have a := k x (Finset.mem_insert_self _ _)
      have ex : ∃ K, x ^ K * b ∈ O := by
        obtain ⟨c, M, c1, c2⟩ := nil x a
        obtain ⟨m, w, hw⟩ := h.w857491
        obtain ⟨s, hs⟩ := h.w012213 _ ((c1.pow m).mul w747348)
        refine ⟨(M + 1) * m, ?_⟩
        rw [pow_mul, c2, smul_pow, hw, smul_mul_assoc, mul_comm 𝒟, mul_smul, ← hs]
        exact O.smul_mem (O.algebraMap_mem s) w
      obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun z => w583709 (by simpa [z] using Nat.find_spec ex)
      refine ⟨x ^ K * b, (IsIntegral.pow (l a.1) K).mul w747348, Nat.find_min ex (by omega), fun y m => ?_⟩
      rcases Finset.mem_insert.1 m with rfl | m
      · have := Nat.find_spec ex
        rwa [hK, pow_succ, mul_right_comm] at this
      · exact mul_assoc _ b y ▸ mul_mem (pow_mem a.1 K) (w462446 y m)
  obtain ⟨t, ht⟩ := h.v704198 l
  obtain ⟨b, w747348, w583709, w462446⟩ := key t fun x m => ht ▸ Submodule.subset_span m
  refine w583709 (e fun x a => ⟨(ht.ge.trans ((Submodule.span_le (p := O.toSubmodule.comap (LinearMap.mulLeft S b))).2 w462446)) a, fun y m => ?_⟩)
  obtain ⟨c, M, c1, c2⟩ := nil x a
  refine h.t1 _ _ (M + 1) ((w747348.mul (l a.1)).mul (l m)) (c1.mul ((w747348.mul (l m)).pow (M + 1))) ?_
  rw [mul_right_comm, mul_comm, mul_pow, c2, smul_mul_assoc]
theorem w583508.w537118 (i : ℕ) (a : A') (a0 : a ≠ 0) (x : L) (m : IsIntegral S x) (k : ι a • x ∈ (Or 𝒟 d i : Subalgebra S L)) :
    x ∈ (Or 𝒟 d i : Subalgebra S L) := by
  induction i generalizing x with
  | zero =>
    obtain ⟨s, e⟩ := h.w012213 x m
    obtain ⟨t, f⟩ := Algebra.mem_bot.1 k
    obtain ⟨w, rfl⟩ := (h.sat a a0 s).1 ⟨t, h.inj (by
      rw [map_mul, map_mul, e, f, ← Algebra.smul_def, ← Algebra.smul_def, smul_comm])⟩
    exact Algebra.mem_bot.2 ⟨w, mul_left_cancel₀ h.v989661 (by rw [← map_mul, e, Algebra.smul_def])⟩
  | succ i ih =>
    rw [w572321] at k ⊢
    intro y b
    have m' := m.mul (h.v063285 i b.1)
    obtain ⟨w456038, w475049⟩ := k y b
    refine ⟨ih _ m' (smul_mul_assoc (ι a) x y ▸ w456038), fun w c => ?_⟩
    obtain ⟨s, e⟩ := h.w012213 _ (m'.mul (h.v063285 i c))
    obtain ⟨t, f⟩ := w475049 w c
    obtain ⟨v, rfl⟩ := (h.sat a a0 s).2 ⟨t, h.inj (by
      rw [map_mul, map_mul, e, ← Algebra.smul_def, ← Algebra.smul_def, f, smul_mul_assoc, smul_mul_assoc, smul_comm])⟩
    exact ⟨v, by rw [← e, map_mul, Algebra.smul_def]⟩
theorem w583508.top : Or 𝒟 d N = integralClosure S L := by
  classical
  have w097175 : Monotone (Or 𝒟 d : ℕ → Subalgebra S L) := monotone_nat_of_le_succ fun i => by rw [w572321]; exact w364052
  refine le_antisymm (h.v063285 N) (by_contra fun n => ?_)
  choose x x1 w838305 using fun i : Fin (N + 1) => SetLike.not_le_iff_exists.1 fun e : Or 𝒟 d (i + 1) ≤ (Or 𝒟 d i : Subalgebra S L) =>
    n ((h.v062926 (h.v063285 i) (by rwa [w572321] at e)).trans (w097175 (Nat.lt_succ_iff.1 i.2)))
  choose s hs using fun i => h.w012213 _ (h.v063285 _ (x1 i))
  obtain ⟨c, c0, w, hw⟩ := h.rk s
  obtain ⟨i, w674330, w399631⟩ := Finset.exists_max_image (Finset.univ.filter (c · ≠ 0)) id (by simpa [Finset.Nonempty, funext_iff] using c0)
  refine w838305 i (h.w537118 i _ (Finset.mem_filter.1 w674330).2 _ (h.v063285 _ (x1 i)) ?_)
  have e : ∑ j, ι (c j) • x j = algebraMap S L w := mul_left_cancel₀ h.v989661 (by
    rw [← map_mul, ← hw, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hs, ← Algebra.smul_def, ← Algebra.smul_def, smul_comm])
  rw [eq_sub_of_add_eq ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans e)]
  refine sub_mem (Subalgebra.algebraMap_mem _ w) (sum_mem fun j m => ?_)
  by_cases z : c j = 0
  · rw [z, map_zero, zero_smul]; exact zero_mem _
  · exact Subalgebra.smul_mem _ (w097175 (Nat.succ_le_of_lt (lt_of_le_of_ne (α := Fin (N + 1)) (w399631 j (by simpa using z))
      (Finset.ne_of_mem_erase m))) (x1 j)) _
end

theorem w044465 {R ι : Type} [CommRing R] [IsDomain R] [CharZero R] [Fintype ι] (a : ι → R) (h : ∀ j, ∑ i, a i ^ (j + 1) = 0) (i : ι) :
    a i = 0 := by
  classical
  let g := ∏ j ∈ Finset.univ.filter (a · ≠ a i), (Polynomial.X - Polynomial.C (a j))
  have e : ∀ x, g.eval x = ∏ j ∈ Finset.univ.filter (a · ≠ a i), (x - a j) := fun x => by simp [g, Polynomial.eval_prod]
  have h1 : ∑ j, g.eval (a j) * a j = 0 := by
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc, ← pow_succ]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not _ (a · = a i), Finset.sum_eq_zero (s := Finset.univ.filter (¬a · = a i)) fun j m => by
    rw [e, Finset.prod_eq_zero m (sub_self _), zero_mul], add_zero,
    Finset.sum_congr rfl fun j m => by rw [(Finset.mem_filter.1 m).2], Finset.sum_const, nsmul_eq_mul] at h1
  refine (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, by simp⟩)))).resolve_left ?_
  rw [e]
  exact Finset.prod_ne_zero_iff.2 fun j m => sub_ne_zero.2 (Finset.mem_filter.1 m).2.symm

section
variable {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L]
  [Algebra A L] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] {d : A}
theorem w112052 (x : L) (m : IsIntegral A x) : ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (ι : Type) (_ : Fintype ι) (a : ι → C) (i : ι),
    (∀ j t, algebraMap A K t = Algebra.trace K L (x ^ j) → algebraMap A C t = ∑ i, a i ^ j) ∧
    (∀ (d : A) M b, IsIntegral A b → x ^ M = d • b → ∀ i, algebraMap A C d ∣ a i ^ M) ∧
    (∀ d : A, d ≠ 0 → ∀ M, algebraMap A C d ∣ a i ^ M → ∃ b, IsIntegral A b ∧ x ^ M = d • b) ∧
    ∀ d : A, d ≠ 0 → ∀ t, algebraMap A C d ∣ algebraMap A C t → d ∣ t := by
  let Ω := AlgebraicClosure L
  have iK := IsFractionRing.injective A K
  refine ⟨integralClosure A Ω, inferInstance, inferInstance, L →ₐ[K] Ω, inferInstance, fun σ => ⟨σ x, m.map (σ.restrictScalars A)⟩,
    IsScalarTower.toAlgHom K L Ω, fun j t e => Subtype.ext ?_, fun d M b k e σ => ⟨⟨σ b, k.map (σ.restrictScalars A)⟩, Subtype.ext ?_⟩,
    fun d d0 M ⟨c, e⟩ => ?_, fun d d0 t ⟨c, e⟩ => ?_⟩
  · simpa [← e, ← IsScalarTower.algebraMap_apply] using trace_eq_sum_embeddings Ω (K := K) (x := x ^ j)
  · show σ x ^ M = algebraMap A Ω d * σ b
    rw [← map_pow, e, ← Algebra.smul_def]
    exact map_smul (σ.restrictScalars A) d b
  · have d1 : algebraMap A L d ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply A K L]; exact (map_ne_zero _).2 ((map_ne_zero_iff _ iK).2 d0)
    have e1 : algebraMap L Ω x ^ M = algebraMap L Ω (algebraMap A L d) * c := congrArg Subtype.val e
    refine ⟨x ^ M / algebraMap A L d, (isIntegral_algebraMap_iff (B := Ω)).1 ?_, by
      rw [Algebra.smul_def, mul_div_cancel₀ _ d1]⟩
    rw [map_div₀, map_pow, e1, mul_div_cancel_left₀ _ ((map_ne_zero _).2 d1)]
    exact c.2
  · have d1 := (map_ne_zero_iff _ iK).2 d0
    have e1 : algebraMap A Ω t = algebraMap A Ω d * c := congrArg Subtype.val e
    rw [IsScalarTower.algebraMap_apply A K Ω, IsScalarTower.algebraMap_apply A K Ω] at e1
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := A) (B := Ω)
      (x := algebraMap A K t / algebraMap A K d)).1 (by
        rw [map_div₀, e1, mul_div_cancel_left₀ _ ((map_ne_zero _).2 d1)]; exact c.2))
    exact ⟨w, iK (by rw [map_mul, hw, mul_div_cancel₀ _ d1])⟩
theorem w932147 (d0 : d ≠ 0) (r : IsRadical d) {x b : L} {M : ℕ} (m : IsIntegral A x) (k : IsIntegral A b) (e : x ^ M = d • b) :
    ∃ t : A, algebraMap A K (d * t) = Algebra.trace K L x := by
  obtain ⟨C, _, _, ι, _, a, i, h1, h2, -, h4⟩ := w112052 (K := K) x m
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := K) m)
  obtain ⟨n, hn⟩ : algebraMap A C t ∈ (Ideal.span {algebraMap A C d}).radical := by
    rw [h1 1 t (by rwa [pow_one])]
    exact sum_mem fun i _ => ⟨M, by rw [pow_one]; exact Ideal.mem_span_singleton.2 (h2 d M b k e i)⟩
  obtain ⟨t, rfl⟩ := r n t (h4 d d0 _ (map_pow (algebraMap A C) t n ▸ Ideal.mem_span_singleton.1 hn))
  exact ⟨t, ht⟩
theorem w707494 [Algebra ℚ A] (d0 : d ≠ 0) {x : L} (m : IsIntegral A x)
    (h : ∀ j, ∃ t : A, algebraMap A K (d * t) = Algebra.trace K L (x ^ (j + 1))) : ∃ b M, IsIntegral A b ∧ x ^ (M + 1) = d • b := by
  obtain ⟨C, _, _, ι, _, a, i, h1, -, h3, -⟩ := w112052 (K := K) x m
  obtain ⟨n, hn⟩ : a i ∈ (Ideal.span {algebraMap A C d}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨l, p⟩
    have := (RingHom.charZero_iff (((Ideal.Quotient.mk P).comp (algebraMap A C)).comp (algebraMap ℚ A)).injective).1 inferInstance
    refine Ideal.Quotient.eq_zero_iff_mem.1 (w044465 (fun i => Ideal.Quotient.mk P (a i)) (fun j => ?_) i)
    obtain ⟨t, ht⟩ := h j
    simp only [← map_pow, ← map_sum, ← h1 _ _ ht]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (l (Ideal.mem_span_singleton.2 (map_dvd _ (dvd_mul_right d t))))
  obtain ⟨b, e⟩ := h3 d d0 (n + 1) ((Ideal.mem_span_singleton.1 hn).trans (pow_dvd_pow _ n.le_succ))
  exact ⟨b, n, e⟩
end

end w399838.K.w536022
