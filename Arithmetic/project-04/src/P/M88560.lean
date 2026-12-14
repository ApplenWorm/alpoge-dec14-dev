import P.M04116
set_option autoImplicit false
noncomputable section
namespace w740347.w821864.w339835
open MvPolynomial Function Filter
open w740347.w196953.w339835 hiding w820043 v584265 w018683 w417043 w094945 w630540 w107538 v929462 pre v537254

variable {σ k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] {u : σ → K} {i : σ} {x y : K}
section
variable [DecidableEq σ]
variable (k u i) in
def w820043 : Subring (K × K) where
  carrier := {x | ∃ P Q : MvPolynomial σ k, aeval (update u i 0) Q ≠ 0 ∧ x.1 * aeval u Q = aeval u P ∧ x.2 * aeval (update u i 0) Q = aeval (update u i 0) P}
  mul_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨P, Q, a, b, c⟩ ⟨P', Q', a', b', c'⟩ => ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_add, map_mul, map_mul, map_mul, ← b, ← b', Prod.fst_add]; ring,
    by rw [map_add, map_mul, map_mul, map_mul, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨0, 1, by simp⟩
  neg_mem' := fun ⟨P, Q, a, b, c⟩ => ⟨-P, Q, a, by rw [map_neg, ← b, Prod.fst_neg]; ring, by rw [map_neg, ← c, Prod.snd_neg]; ring⟩
theorem v584265 (h : AlgebraicIndependent k u) {y'} (a : (x, y) ∈ w820043 k u i) (b : (x, y') ∈ w820043 k u i) : y = y' := by
  obtain ⟨P, Q, a, b, c⟩ := sub_mem a b
  exact sub_eq_zero.1 ((mul_eq_zero.1 (c.trans (show aeval _ P = 0 by
    rw [h.eq_zero_of_aeval_eq_zero P (by simpa using b.symm), map_zero]))).resolve_right a)
theorem w688498 (c : k) : (algebraMap k K c, algebraMap k K c) ∈ w820043 k u i := ⟨C c, 1, by simp⟩
theorem w018683 (h : (x, y) ∈ w820043 k u i) : ∃ (d : K) (s : Finset k), ∀ (V W F L : Type) [CommRing V] [CommRing W] [Field F] [Field L]
    [Algebra F L] (ι₀ : V →+* k) (ι : W →+* K) (j : V →+* W) (r₀ : V →+* F) (r : W →+* L) (u' : σ → W) (x' y' d' : W), Injective ι →
    ι.comp j = (algebraMap k K).comp ι₀ → r.comp j = (algebraMap F L).comp r₀ → ↑s ⊆ Set.range ι₀ → ι ∘ u' = u → ι x' = x → ι y' = y →
      ι d' = d → (r x', r y') ∈ w820043 F (r ∘ u') i := by
  classical
  obtain ⟨P, Q, n, s, t⟩ := h
  refine ⟨(aeval (update u i 0) Q)⁻¹, P.coeffs ∪ Q.coeffs, ?_⟩
  rintro V W F L _ _ _ _ _ ι₀ ι j r₀ r u x y d inj a b m rfl rfl rfl c
  rw [Finset.coe_union, Set.union_subset_iff] at m
  obtain ⟨P, rfl⟩ := mem_range_map_iff_coeffs_subset.2 m.1
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset.2 m.2
  have e₀ : ∀ {F B : Type} [CommRing F] [CommRing B] [Algebra F B] {f : W →+* B} {g : V →+* F}, f.comp j = (algebraMap F B).comp g →
      ∀ P, aeval (f ∘ u) (map g P) = f (eval₂Hom j u P) ∧ aeval (update (f ∘ u) i 0) (map g P) = f (eval₂Hom j (update u i 0) P) :=
    fun {_ _ _ _ _ f g} h P => by
      rw [← map_zero f, ← comp_update]
      simp only [aeval_eq_eval₂Hom, eval₂Hom_map_hom, map_eval₂Hom, h]
      exact ⟨rfl, rfl⟩
  simp only [e₀ a, ← map_mul] at n s t c
  refine ⟨map r₀ P, map r₀ Q, ?_⟩
  simp only [e₀ b, ← map_mul, inj s, inj t, and_self, and_true]
  exact right_ne_zero_of_mul_eq_one (a := r d) (by rw [← map_mul, show d * eval₂Hom j (update u i 0) Q = 1 from
    inj (by rw [map_mul, c, inv_mul_cancel₀ n, map_one]), map_one])
theorem w417043 [Algebra k L] (h : AlgebraicIndependent k u) (M : Submodule k L) (φ : L →ₗ[k] K)
    (a : ∀ x ∈ M, ∃ y, (φ x, y) ∈ w820043 k u i) : ∃ T : L →ₗ[k] K, ∀ x ∈ M, (φ x, T x) ∈ w820043 k u i := by
  choose t ht using fun x : M => a x x.2
  obtain ⟨T, e⟩ := LinearMap.exists_extend (p := M) ⟨⟨t, fun x y => v584265 h (ht _) (by simpa using add_mem (ht x) (ht y))⟩,
    fun c x => v584265 h (ht _) (by simpa [← Algebra.smul_def] using mul_mem (w688498 c) (ht x))⟩
  exact ⟨T, fun x m => (show T x = t ⟨x, m⟩ from LinearMap.congr_fun e ⟨x, m⟩) ▸ ht ⟨x, m⟩⟩
theorem w094945 [Fintype σ] {p : ℕ} (p0 : 0 < p) (pf : ∀ c : k, ∃ d, d ^ p = c) {C : K →+ K} (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (a : (x, y) ∈ w820043 k u i) :
    ∃ y, (C x, y) ∈ w820043 k u i := by
  have c : ∀ P : MvPolynomial σ k, C (aeval u P) ∈ (aeval (R := k) u).range := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add P Q a b => rw [map_add, map_add]; exact add_mem a b
    | monomial α n =>
      obtain ⟨n, rfl⟩ := pf n
      rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_pow, lin, show ∏ j, u j ^ α j =
        (∏ j, u j ^ (α j / p)) ^ p * ∏ j, u j ^ (⟨α j % p, Nat.mod_lt _ p0⟩ : Fin p).1 by
          simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.div_add_mod'], lin, mon]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (prod_mem fun j _ => pow_mem ((AlgHom.mem_range _).2 ⟨X j, aeval_X ..⟩) _)
        (by split_ifs <;> simp))
  obtain ⟨P, Q, a, b, -⟩ := a
  obtain ⟨R, e⟩ := (AlgHom.mem_range _).1 (c (P * Q ^ (p - 1)))
  refine ⟨_, R, Q, a, ?_, div_mul_cancel₀ _ a⟩
  rw [e, map_mul, map_pow, ← b, mul_assoc, mul_pow_sub_one p0.ne', mul_comm, mul_comm x, lin]
theorem w630540 [Finite σ] (h : AlgebraicIndependent k u) (top : IntermediateField.adjoin k (Set.range u) = ⊤) (A : ValuationSubring K)
    (q : ∀ c, algebraMap k K c ∈ A) (s : A.valuation (u i) < 1)
    (g : ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → A.valuation (aeval (fun j => u j.1) P) = 1) :
    w265173 A (u i) ∧ ∀ x ∈ A, ∃ y, (x, y) ∈ w820043 k u i ∧ (A.valuation x < 1 → y = 0) := by
  have m : ∀ j, u j ∈ A := fun j => (A.valuation_le_one_iff _).1 (if e : j = i then e ▸ s.le else by simpa using (g _ (X_ne_zero ⟨j, e⟩)).le)
  have u0 := h.ne_zero i
  have d : ∀ P : MvPolynomial σ k, X i ∣ P - aeval (update X i 0) P := fun P => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
    (AlgHom.congr_fun (algHom_ext (f := Ideal.Quotient.mkₐ k _) (g := (Ideal.Quotient.mkₐ k _).comp (aeval (update X i 0))) fun j => by
      by_cases e : j = i <;> simp [e]) P))
  have e : ∀ P : MvPolynomial σ k, aeval u (aeval (update (X (R := k)) i 0) P) = aeval (update u i 0) P := fun P =>
    (comp_aeval_apply ..).trans (by congr 2; exact funext fun j => by by_cases e : j = i <;> simp [e])
  have a : ∀ P : MvPolynomial σ k, aeval (update u i 0) P ≠ 0 → A.valuation (aeval u P) = 1 := fun P n => by
    obtain ⟨R, r⟩ := d P
    have t : aeval (fun j : {j // j ≠ i} => u j.1) (aeval (fun j => if e : j = i then 0 else (X ⟨j, e⟩ : MvPolynomial _ k)) P) =
        aeval (update u i 0) P := (comp_aeval_apply ..).trans (by congr 2; exact funext fun j => by by_cases e : j = i <;> simp [e])
    have v := t ▸ g _ fun z => n (by rw [← t, z, map_zero])
    have w : aeval u R ∈ A := eval₂_mem (fun _ _ => q _) m
    rw [eq_add_of_sub_eq r, map_add, e, map_mul, aeval_X, Valuation.map_add_eq_of_lt_right _ ((w335847 A s w).trans_eq v.symm), v]
  have f : ∀ P : MvPolynomial σ k, aeval u P ≠ 0 → ∃ (n : ℕ) (R : MvPolynomial σ k), aeval u P = u i ^ n * aeval u R ∧
      aeval (update u i 0) R ≠ 0 := fun P n => by
    obtain ⟨l, R, r, rfl⟩ := WfDvdMonoid.max_power_factor (fun z => n (by rw [z, map_zero]) : P ≠ 0) (X_prime (i := i)).irreducible
    exact ⟨l, R, by simp, fun z => r (by simpa only [h.eq_zero_of_aeval_eq_zero _ ((e R).trans z), sub_zero] using d R)⟩
  have t : ∀ x : K, x ≠ 0 → ∃ (n : ℤ) (y : K), A.valuation (x / u i ^ n) = 1 ∧ (x / u i ^ n, y) ∈ w820043 k u i := fun x n => by
    obtain ⟨y, z, rfl⟩ := (IntermediateField.mem_adjoin_range_iff ..).1 (top.ge (IntermediateField.mem_top (x := x)))
    obtain ⟨l, P, c, b⟩ := f y (div_ne_zero_iff.1 n).1
    obtain ⟨l', Q, c', b'⟩ := f z (div_ne_zero_iff.1 n).2
    have q := right_ne_zero_of_mul (c' ▸ (div_ne_zero_iff.1 n).2)
    refine ⟨l - l', aeval (update u i 0) P / aeval (update u i 0) Q, ?_⟩
    rw [c, c', show u i ^ l * aeval u P / (u i ^ l' * aeval u Q) / u i ^ (l - l' : ℤ) = aeval u P / aeval u Q by
      rw [zpow_sub₀ u0]; simp only [zpow_natCast]; field_simp]
    exact ⟨by rw [map_div₀, a P b, a Q b', div_one], P, Q, b', div_mul_cancel₀ _ q, div_mul_cancel₀ _ b'⟩
  refine ⟨⟨u0, s, fun x n => (t x n).imp fun _ ⟨_, a, _⟩ => ⟨(A.valuation_le_one_iff _).1 a.le, (A.valuation_le_one_iff _).1
    (by rw [map_inv₀, a, inv_one])⟩⟩, fun x c => ?_⟩
  obtain rfl | n := eq_or_ne x 0
  · exact ⟨0, zero_mem _, fun _ => rfl⟩
  obtain ⟨(_ | l) | l, y, a, b⟩ := t x n
  · exact ⟨y, by simpa using b, fun z => absurd (by simpa using a) z.ne⟩
  · exact ⟨0, by simpa [u0, ← zpow_natCast (u i), zpow_ne_zero] using mul_mem b (pow_mem (show (u i, 0) ∈ w820043 k u i from ⟨X i, 1, by simp⟩) (l + 1)), fun _ => rfl⟩
  · refine absurd a (ne_of_lt ?_)
    rw [zpow_negSucc, div_inv_eq_mul, pow_succ, ← mul_assoc, mul_comm]
    exact w335847 A s (mul_mem c (pow_mem (m i) l))
end
theorem v929462 [Algebra k L] (u : σ → L) (h : FiniteDimensional (IntermediateField.adjoin k (Set.range u)) L) : ∃ (K : Type) (_ : Field K)
    (_ : Algebra k K) (_ : Algebra K L) (_ : IsScalarTower k K L) (v : σ → K), FiniteDimensional K L ∧ algebraMap K L ∘ v = u ∧
      IntermediateField.adjoin k (Set.range v) = ⊤ := by
  refine ⟨IntermediateField.adjoin k (Set.range u), inferInstance, inferInstance, inferInstance, inferInstance,
    fun j => ⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩, h, rfl, eq_top_iff.2 fun ⟨x, m⟩ _ => ?_⟩
  induction m using IntermediateField.adjoin_induction with
  | mem x m => exact m.elim fun j e => IntermediateField.subset_adjoin _ _ ⟨j, Subtype.ext e⟩
  | algebraMap c => exact IntermediateField.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem (a trivial) (b trivial)
  | inv _ _ a => exact inv_mem (a trivial)
  | mul _ _ _ _ a b => exact mul_mem (a trivial) (b trivial)
theorem w047266 [CharZero K] {S : IntermediateField k K} (w504903 : S = ⊤) : FiniteDimensional S K ∧ Algebra.IsSeparable S K := by
  have : FiniteDimensional S K := .of_surjective (Algebra.linearMap _ K) fun x => ⟨⟨x, w504903.ge trivial⟩, rfl⟩
  exact ⟨this, inferInstance⟩
variable [Algebra k L] [Algebra K L] [IsScalarTower k K L] [DecidableEq σ]
theorem w107538 (top : IntermediateField.adjoin k (Set.range u) = ⊤) (D : Derivation k L L)
    (h : ∀ j, D (algebraMap K L (u j)) = if i = j then 1 else 0) : ∃ D' : Derivation k K K, ∀ j, D' (u j) = if i = j then 1 else 0 := by
  have inj := (algebraMap K L).injective
  choose d hd using fun x : K => show D (algebraMap K L x) ∈ (algebraMap K L).range by
    refine IntermediateField.adjoin_induction k (p := fun x _ => D (algebraMap K L x) ∈ (algebraMap K L).range) ?_ (fun c => ?_)
      (fun a b _ _ s t => ?_) (fun a _ s => ?_) (fun a b _ _ s t => ?_) (top.ge (IntermediateField.mem_top (x := x)))
    · rintro _ ⟨j, rfl⟩
      rw [h]; split_ifs <;> simp
    · rw [← IsScalarTower.algebraMap_apply, D.map_algebraMap]; exact zero_mem _
    · rw [map_add, map_add]; exact add_mem s t
    · rw [map_inv₀, Derivation.leibniz_inv]; exact mul_mem ⟨-a⁻¹ ^ 2, by simp⟩ s
    · rw [map_mul, Derivation.leibniz]; exact add_mem (mul_mem ⟨a, rfl⟩ t) (mul_mem ⟨b, rfl⟩ s)
  exact ⟨.mk' ⟨⟨d, fun a b => inj (by simp [hd])⟩, fun c a => inj (by simp [hd, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])⟩
    fun a b => inj (by simp [hd]), fun j => inj (by simp [hd, h])⟩
variable [CharZero K] [CharZero L] [FiniteDimensional K L]
theorem v537254 (O : ValuationSubring L) (q₀ : ∀ c, algebraMap k L c ∈ O) {π : K} (u : w265173 (O.comap (algebraMap K L)) π) {G : Submodule k L}
    {H : ℕ → Submodule k L} (I : Finset ℕ) (fg : G.FG) (w941228 : ∀ r, (H r).FG) {s : ℕ} (s0 : 0 < s) {J g w : L} (w579066 : w ≠ 0)
    (hy : (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
      O.valuation (η * J * algebraMap K L π) ^ s < O.valuation w ^ r)) (w757149 : O.valuation w ≤ O.valuation (g * J * algebraMap K L π) ^ s) :
    ∃ (h : L) (n : ℕ) (N : Submodule (O.comap (algebraMap K L)) L), N.FG ∧ Algebra.trace K L (h * g * J) ∉ O.comap (algebraMap K L) ∧
      (∀ x ∈ N, Algebra.trace K L x ∈ O.comap (algebraMap K L) ∧ ∀ γ ∈ G, h ^ s * γ * x ∈ N) ∧
      ∀ r ∈ I, ∀ x ∈ G ^ n * H r, h ^ (s * n + r) * x * J ∈ N := by
  classical
  have q : ∀ c : ℚ, (c : L) ∈ O := fun c => map_ratCast (algebraMap k L) c ▸ q₀ c
  obtain ⟨ι, _, O', o, c, int, tr⟩ := w002935 (K := K) O
  have u' : ∀ i, w265173 ((O' i).comap (algebraMap K L)) π := fun i => c i ▸ u
  have q' : ∀ i (a : ℚ), (a : L) ∈ O' i := fun i a => map_ratCast (algebraMap K L) a ▸
    (c i).ge (show algebraMap K L a ∈ O from (map_ratCast (algebraMap K L) a).symm ▸ q a)
  have q₁ : ∀ i a, algebraMap k L a ∈ O' i := fun i a => IsScalarTower.algebraMap_apply k K L a ▸
    (c i).ge (show algebraMap K L _ ∈ O from IsScalarTower.algebraMap_apply k K L a ▸ q₀ a)
  obtain ⟨h₀, h1, h2⟩ := w305471 O O' q' o fun i => v709014 O u (u' i)
  generalize he : g * J * algebraMap K L π = e at w757149
  have wp : 0 < O.valuation w := zero_lt_iff.2 ((map_ne_zero _).2 w579066)
  have e0 : e ≠ 0 := fun z => by simp [z, s0.ne', w579066] at w757149
  choose γ g1 g2 using fun i => w140016 (O' i) (q₁ i) fg
  choose η e1 e2 using fun i r => w140016 (O' i) (q₁ i) (w941228 r)
  obtain ⟨κ, w450000, hk⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i : {i // O' i ≠ O} => v447657 _ (u' i)
    (a := h₀ ^ s) (by rw [map_pow]; exact pow_lt_one₀ zero_le (h2 i i.2) s0.ne') (e⁻¹ ^ s * γ i))).exists
  have w716966 : O.valuation (h₀ ^ κ * e⁻¹) ^ s * O.valuation w ≤ 1 := by
    have := O.valuation.map_one_add_of_lt (h1 κ)
    rw [add_sub_cancel] at this
    rw [map_mul, this, one_mul, map_inv₀, inv_pow]
    exact inv_mul_le_one_of_le₀ w757149 zero_le
  generalize hh : h₀ ^ κ * e⁻¹ = h at w716966
  have hp : 0 < O.valuation h ^ s := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hh ▸ mul_ne_zero (fun z => by simpa [z] using h1 κ)
    (inv_ne_zero e0)))) s
  have a : ∀ i, (O' i).valuation (h ^ s * γ i) < 1 ∨ (h ^ s * γ i ∈ O' i ∧ ∀ r ∈ I,
      (O' i).valuation (h ^ r * (η i r * J * algebraMap K L π)) < 1) := fun i => by
    by_cases z : O' i = O
    · rw [z]
      refine hy.imp (fun y => ?_) fun y => ⟨(O.valuation_le_one_iff _).1 ?_, fun r m => lt_of_pow_lt_pow_left₀ s zero_le_one ?_⟩
      · rw [map_mul, map_pow]; exact (mul_lt_mul_of_pos_left (y _ (g1 i)) hp).trans_le w716966
      · rw [map_mul, map_pow]; exact (mul_le_mul_right (y.1 _ (g1 i)) _).trans w716966
      · rw [map_mul, map_pow, mul_pow, ← pow_mul, mul_comm r, pow_mul, one_pow]
        exact (mul_lt_mul_of_pos_left (y.2 r m _ (e1 i r)) (pow_pos hp r)).trans_le (mul_pow (M := O.ValueGroup) .. ▸ pow_le_one₀ zero_le w716966)
    · refine .inl ?_
      rw [← hh, mul_pow, ← pow_mul, mul_comm κ, pow_mul, mul_assoc]
      exact hk ⟨i, z⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 fun i => (eventually_all_finset I).2 fun r m => show ∀ᶠ n in atTop, (O' i).valuation
    ((h ^ s * γ i) ^ n * (h ^ r * (η i r * J * algebraMap K L π))) < 1 from (a i).elim (v447657 _ (u' i) · _) fun y => .of_forall fun n =>
      mul_comm (G := L) .. ▸ w335847 _ (y.2 r m) (pow_mem y.1 n)).exists
  let N : Submodule (O.comap (algebraMap K L)) L := ⟨⟨⟨{x | ∀ i, (O' i).valuation (x * algebraMap K L π) < 1},
    fun a b i => add_mul (R := L) .. ▸ (O' i).valuation.map_add_lt (a i) (b i)⟩, by simp⟩, fun a x b i => by
      rw [Algebra.smul_def, mul_assoc, mul_comm]; exact w335847 _ (b i) ((c i).ge a.2)⟩
  have t : ∀ x, Algebra.trace K L (x * algebraMap K L π) = π * Algebra.trace K L x := fun x => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine ⟨h, n, N, ?_, fun z => ?_, fun x m => ⟨by_contra fun z => ?_, fun y b i => ?_⟩, fun r m x b i => (hn i r m).trans_le' ?_⟩
  · have := w318652 u
    have := IsIntegralClosure.finite (O.comap (algebraMap K L)) K L (integralClosure (O.comap (algebraMap K L)) L)
    refine Submodule.fg_of_fg_map_injective (LinearMap.mulRight _ (algebraMap K L π)) (mul_left_injective₀ (by simp [u.1]))
      ((Module.Finite.iff_fg (N := (integralClosure _ L).toSubmodule).1 this).of_le ?_)
    rintro _ ⟨x, m, rfl⟩
    exact int _ fun i => ((O' i).valuation_le_one_iff _).1 (m i).le
  · have := tr (h₀ ^ κ) (fun i => if O' i = O then 1 else 0) fun i => by
      split_ifs with z
      · rw [z]; simpa using h1 κ
      · simpa using pow_lt_one₀ zero_le (h2 i z) w450000.ne'
    rw [show h₀ ^ κ = h * g * J * algebraMap K L π by rw [mul_assoc h, mul_assoc h, he, ← hh, inv_mul_cancel_right₀ e0], t] at this
    obtain ⟨i, o⟩ := o
    have n : ((∑ i, if O' i = O then 1 else 0 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 fun z => by
      simpa [o] using Finset.sum_eq_zero_iff.1 z i (Finset.mem_univ i)
    generalize (∑ i, if O' i = O then 1 else 0 : ℕ) = l at n this
    refine (v863990 (O.comap (algebraMap K L)) n (natCast_mem _ _) (by simpa using q (l : ℚ)⁻¹)).not_lt ?_
    simpa only [sub_sub_cancel] using Valuation.map_sub_lt _ (w335847 _ u.2.1 z) this
  · have := tr _ 0 fun i => by simpa only [Pi.zero_apply, Nat.cast_zero, sub_zero] using m i
    simp only [t, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, sub_zero] at this
    have n : Algebra.trace K L x ≠ 0 := fun e => z (e ▸ zero_mem _)
    obtain ⟨j, a, b⟩ := u.2.2 _ n
    have pa := (ValuationSubring.valuation_le_one_iff ..).1 u.2.1.le
    have p0 := u.1
    obtain j | j := j
    · exact z (by simpa [p0] using mul_mem a (pow_mem pa j))
    · refine (w335847 _ this (mul_mem b (pow_mem pa j))).ne ((congrArg _ ?_).trans (map_one _))
      simp [pow_succ]
      field_simp
  · rw [mul_assoc, mul_comm]
    refine w335847 _ (m i) (((O' i).valuation_le_one_iff _).1 (.trans ?_ ((a i).elim le_of_lt fun y => ((O' i).valuation_le_one_iff _).2 y.1)))
    rw [map_mul, map_mul]
    exact mul_le_mul_right (g2 i y b) _
  · rw [show (h ^ s * γ i) ^ n * (h ^ r * (η i r * J * algebraMap K L π)) = h ^ (s * n + r) * (γ i ^ n * η i r) * J * algebraMap K L π by ring]
    simp only [map_mul _ _ J, map_mul _ _ (algebraMap K L π), map_mul _ (h ^ _)]
    gcongr
    exact w788416 _ (g2 i) (e2 i r) n x b
theorem pre [Finite σ] (ind : AlgebraicIndependent k u)
    (top : IntermediateField.adjoin k (Set.range u) = ⊤) (O : ValuationSubring L) (q : ∀ c, algebraMap k L c ∈ O)
    (w942729 : O.valuation (algebraMap K L (u i)) < 1)
    (ga : ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (aeval (fun j => algebraMap K L (u j.1)) P) = 1) {G M : Submodule k L}
    {H : ℕ → Submodule k L} (I : Finset ℕ) (fg : G.FG) (w941228 : ∀ r, (H r).FG) (w357546 : M.FG) {s : ℕ} (s0 : 0 < s) {J g w : L} (w579066 : w ≠ 0)
    (hy : (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
      O.valuation (η * J * algebraMap K L (u i)) ^ s < O.valuation w ^ r)) (w656176 : g ∈ M)
    (w757149 : O.valuation w ≤ O.valuation (g * J * algebraMap K L (u i)) ^ s) : ∃ (A : ValuationSubring K) (h : L) (n : ℕ) (m : Finset L) (κ : K)
      (T : L →ₗ[k] K), (∀ a ∈ A, ∃ b, (a, b) ∈ w820043 k u i) ∧ J ≠ 0 ∧ (κ, 0) ∈ w820043 k u i ∧
      (∀ x ∈ M, (κ * Algebra.trace K L (h * J * x), T x) ∈ w820043 k u i) ∧ M ⊓ LinearMap.ker T < M ∧
      (∀ x ∈ m, Algebra.trace K L x ∈ A ∧ ∀ γ ∈ G, h ^ s * γ * x ∈ Submodule.span A (m : Set L)) ∧
      ∀ r ∈ I, ∀ x ∈ G ^ n * H r, h ^ (s * n + r) * x * J ∈ Submodule.span A (m : Set L) := by
  have q' : ∀ c, algebraMap k K c ∈ O.comap (algebraMap K L) := fun c =>
    show algebraMap K L _ ∈ O from IsScalarTower.algebraMap_apply k K L c ▸ q c
  obtain ⟨un, ev⟩ := w630540 ind top (O.comap (algebraMap K L)) q' ((w308652 ..).2 w942729) fun P n => by
    have e : O.valuation (algebraMap K L _) = 1 := (congrArg O.valuation (comp_aeval_apply (fun j : {j // j ≠ i} => u j.1)
      (IsScalarTower.toAlgHom k K L) P)).trans (ga P n)
    exact (((O.comap (algebraMap K L)).valuation_le_one_iff _).2 ((O.valuation_le_one_iff _).1 e.le)).eq_of_not_lt fun z =>
      e.not_lt ((w308652 ..).1 z)
  obtain ⟨h, n, N, ⟨m, rfl⟩, w408590, n1, w570428⟩ := v537254 O q un I fg w941228 s0 w579066 hy w757149
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[k] K, ∀ x, Λ x = Algebra.trace K L (h * J * x) :=
    ⟨(Algebra.trace K L).restrictScalars k ∘ₗ LinearMap.mulLeft k _, fun _ => rfl⟩
  obtain ⟨_, ⟨g₁, m₁, rfl⟩, w382937⟩ := w140016 (O.comap (algebraMap K L)) q' (w357546.map Λ)
  have w641148 := (not_le.1 (mt (ValuationSubring.valuation_le_one_iff ..).1 w408590)).trans_le (w382937 _ ⟨g, w656176, by rw [hΛ, mul_right_comm]⟩)
  have w942729 : (O.comap (algebraMap K L)).valuation (Λ g₁)⁻¹ < 1 := (map_inv₀ ..).trans_lt (inv_lt_one_of_one_lt₀ w641148)
  obtain ⟨_, w977435, z0⟩ := ev _ ((ValuationSubring.valuation_le_one_iff ..).1 w942729.le)
  obtain rfl := z0 w942729
  have w521630 : ∀ a ∈ O.comap (algebraMap K L), ∃ b, (a, b) ∈ w820043 k u i := fun a h => (ev a h).imp fun _ => And.left
  obtain ⟨T, hT⟩ := w417043 ind M (LinearMap.mulLeft k (Λ g₁)⁻¹ ∘ₗ Λ) fun x m => w521630 _ ((ValuationSubring.valuation_le_one_iff ..).1
    ((map_mul ..).trans_le (by rw [map_inv₀]; exact inv_mul_le_one_of_le₀ (w382937 _ ⟨x, m, rfl⟩) zero_le)))
  refine ⟨_, h, n, m, _, T, w521630, fun e => w408590 (by rw [e, mul_zero, map_zero]; exact zero_mem _), w977435, fun x a => hΛ x ▸ hT x a,
    inf_lt_left.2 fun l => zero_ne_one ((l m₁).symm.trans (v584265 ind (hT _ m₁) ?_)), fun x a => n1 x (Submodule.subset_span a), w570428⟩
  rw [show (LinearMap.mulLeft k (Λ g₁)⁻¹ ∘ₗ Λ) g₁ = 1 from inv_mul_cancel₀ fun e => by simp [e] at w641148]
  exact one_mem _

end w740347.w821864.w339835
