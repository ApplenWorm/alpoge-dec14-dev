import P.M29677

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial

theorem w118080 {d : ℕ} (S : Finset ℂ) (h : ∀ z ∈ S, IsIntegral ℚ z ∧ (minpoly ℚ z).natDegree ≤ d) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty]; exact IntermediateField.finrank_bot.le
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, Finset.card_insert_of_notMem ha, pow_succ']
    exact (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul
      ((IntermediateField.adjoin.finrank (h a (by simp)).1).trans_le (h a (by simp)).2) (ih fun z m => h z (by simp [m])))
theorem w397363 {P : ℚ[X]} (P0 : P ≠ 0) {d q : ℕ} (dg : P.natDegree ≤ d + 1) (q0 : 0 < q)
    (h : ∀ χ ∈ P.rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1) {M : IntermediateField ℚ ℂ} (e : M = .adjoin ℚ (P.rootSet ℂ)) :
    (∃ S, M = .adjoin ℚ S ∧ ∀ z ∈ S, IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ q) ∧ FiniteDimensional ℚ M ∧
      Module.finrank ℚ M ≤ (d + 1) ^ (d + 1) ∧ ∀ z ∈ M, ∀ σ : ℂ ≃+* ℂ, σ z ∈ M ∧ σ (star z) = star (σ z) := by
  classical
  subst e
  have st (σ : ℂ ≃+* ℂ) (z) (m : z ∈ P.rootSet ℂ) : σ z ∈ P.rootSet ℂ := rootSet_mapsTo (σ : ℂ →+* ℂ).toRatAlgHom m
  have w583643 (z) (m : z ∈ P.rootSet ℂ) : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨P, P0, aeval_eq_zero_of_mem_rootSet m⟩
  refine ⟨⟨((q : ℂ) * ·) '' P.rootSet ℂ, le_antisymm (IntermediateField.adjoin_le_iff.2 fun z m => ?_)
    (IntermediateField.adjoin_le_iff.2 ?_), ?_⟩, IntermediateField.finiteDimensional_adjoin w583643, ?_, fun z m σ => ?_⟩
  · rw [← mul_div_cancel_left₀ z (Nat.cast_ne_zero.2 q0.ne' : (q : ℂ) ≠ 0)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨z, m, rfl⟩) (natCast_mem _ q)
  · rintro _ ⟨z, m, rfl⟩; exact mul_mem (natCast_mem _ q) (IntermediateField.subset_adjoin _ _ m)
  · rintro _ ⟨z, m, rfl⟩; exact ⟨(h z m).1, fun σ => by simp [(h _ (st σ z m)).2]⟩
  · rw [rootSet_def]
    refine (w118080 _ fun z m => ?_).trans (Nat.pow_le_pow_right d.succ_pos ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans dg))))
    replace m : z ∈ P.rootSet ℂ := by rwa [rootSet_def]
    exact ⟨w583643 z m, (natDegree_le_of_dvd (minpoly.dvd ℚ z (aeval_eq_zero_of_mem_rootSet m)) P0).trans dg⟩
  · induction m using IntermediateField.adjoin_induction with
    | mem z m => exact ⟨IntermediateField.subset_adjoin _ _ (st σ z m), by
        rw [Complex.star_def, ← Complex.inv_eq_conj (h z m).2, ← Complex.inv_eq_conj (h _ (st σ z m)).2, map_inv₀]⟩
    | algebraMap r => simp
    | add x y _ _ a b => exact ⟨map_add σ x y ▸ add_mem a.1 b.1, by rw [star_add, map_add, map_add, star_add, a.2, b.2]⟩
    | inv x _ a => exact ⟨map_inv₀ σ x ▸ inv_mem a.1, by rw [star_inv₀, map_inv₀, map_inv₀, star_inv₀, a.2]⟩
    | mul x y _ _ a b => exact ⟨map_mul σ x y ▸ mul_mem a.1 b.1, by rw [star_mul', map_mul, map_mul, star_mul', a.2, b.2]⟩
def w840385 : IntermediateField ℚ ℂ := (RingHom.eqLocusField (starRingEnd ℂ) (.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem w454833 {P : ℚ[X]} (P0 : P ≠ 0) {q₀ q : ℕ} (h0 : 0 < q₀) (h : ∀ χ ∈ P.rootSet ℂ, IsIntegral ℤ (q * χ) ∧ ‖χ‖ = 1) :
    P * (X ^ q₀ - C 1) ≠ 0 ∧ (∀ χ : ℂ, χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ ↔ χ ∈ P.rootSet ℂ ∨ χ ^ q₀ = 1) ∧
      ∀ χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ, IsIntegral ℤ (q * χ : ℂ) ∧ ‖χ‖ = 1 := by
  have a := mul_ne_zero P0 (X_pow_sub_C_ne_zero h0 (1 : ℚ))
  have b (χ : ℂ) : χ ∈ (P * (X ^ q₀ - C 1)).rootSet ℂ ↔ χ ∈ P.rootSet ℂ ∨ χ ^ q₀ = 1 := by
    rw [mem_rootSet_of_ne a, mem_rootSet_of_ne P0]; simp [sub_eq_zero]
  exact ⟨a, b, fun χ m => ((b χ).1 m).elim (h χ) fun e => ⟨(isIntegral_natCast q).mul (IsIntegral.of_pow h0 (e ▸ isIntegral_one)),
    Complex.norm_eq_one_of_pow_eq_one e h0.ne'⟩⟩
theorem w857491 {a b k c x : ℕ} (h : a ≤ (b + 2) ^ k) (p : x ≤ (a + 2) ^ c) : x ≤ (b + 2) ^ ((k + 2) * c) := by
  rw [pow_mul]
  refine p.trans (Nat.pow_le_pow_left ?_ c)
  have : 0 < (b + 2) ^ k := by positivity
  rw [pow_add]; nlinarith [Nat.zero_le ((b + 2) ^ k * b), Nat.zero_le ((b + 2) ^ k * b ^ 2)]
theorem w144581 {b j k q X : ℕ} (h : q ≤ (b + 2) ^ j) (p : X ≤ (b + 2) ^ k) : X + X * (q * X) ≤ (b + 2) ^ (k + (j + k) + 1) := by
  have a : X * (q * X) ≤ (b + 2) ^ (k + (j + k)) := by rw [pow_add, pow_add]; gcongr
  have c := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right k (j + k)))
  rw [pow_succ]; nlinarith [Nat.zero_le ((b + 2) ^ (k + (j + k)) * b)]
theorem w233927 {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ z : ℤ, (z : ℚ) = r :=
  IsIntegrallyClosed.algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (B := ℂ)).1 h)
theorem w978337 {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℚ} (h : A.rank = n) : ∃ B : Matrix (Fin n) (Fin m) ℚ, B * A = 1 := by
  obtain ⟨S, e⟩ := A.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := A.mulVecLin.finrank_range_add_finrank_ker; rw [← Matrix.rank, h, Module.finrank_fin_fun] at this; omega))
  exact ⟨LinearMap.toMatrix' S, by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp]; exact (congrArg _ e).trans LinearMap.toMatrix'_id⟩

variable {n : ℕ} {L : w148367 n} {K a : Type} [Field K] {T : Submodule K (w295602 n K)} (R : w288919 L T)
theorem w395087 {W : Submodule K (w295602 n K)} (p : T ≤ W) {y : w295602 n K} (h : ∀ j, R.π j *ᵥ y = 0 ∨ R.z j ∈ W) : y ∈ W := by
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y)]
  exact add_mem (p (R.dec y).1) (sum_mem fun j _ => (h j).elim (· ▸ zero_mem _)
    fun m => (Submodule.span_singleton_le_iff_mem _ _).2 m ((R.dec y).2 j))
theorem w915545 {A B : w427199 n K} (p : ∀ s ∈ T, A *ᵥ s = B *ᵥ s) (h : ∀ j, A *ᵥ R.z j = B *ᵥ R.z j) : A = B :=
  w231635 fun _ => w395087 R (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin) p fun j => .inr (h j)
theorem w318323 : R.m ≤ n := by
  simpa using (Fintype.linearIndependent_iff.2 fun g e i => by
    have := congrArg (R.π i *ᵥ ·) e
    simp only [mulVec_sum, mulVec_smul, mulVec_zero] at this
    rw [Finset.sum_eq_single i (fun j _ n => by rw [(R.w314679 j).2.2.1 i n.symm, smul_zero]) (by simp), (R.w314679 i).2.1] at this
    exact (smul_eq_zero_iff_left (R.w314679 i).1).1 this : LinearIndependent K R.z).fintype_card_le_finrank
theorem w770393 : Function.Involutive R.w571971 := fun i => R.inj _ _ fun s m => by rw [((R.w648953 s m).2 _).2, ((R.w648953 s m).2 _).2, neg_neg]
theorem w262097 {A : w427199 n K} {u : Fin R.m → K} (p : ∀ s ∈ T, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = u j • R.z j) :
    A = 1 + ∑ j, (u j - 1) • R.π j := w915545 R (fun s m => by
      simp [p s m, add_mulVec, sum_mulVec, smul_mulVec, (R.w314679 _).2.2.2 s m]) fun j => by
  rw [add_mulVec, sum_mulVec, Finset.sum_eq_single j (fun k _ n => by rw [smul_mulVec, (R.w314679 j).2.2.1 k n, smul_zero]) (by simp),
    smul_mulVec, (R.w314679 j).2.1, one_mulVec, h, sub_smul, one_smul, add_sub_cancel]
variable [CharZero K]
theorem w137249 (k j : Fin R.m) : R.A k (R.w571971 j) = -R.A k j := Int.cast_injective (α := K) <| by
  rw [Int.cast_neg, ← ((R.co k).2.2 _).1, ← ((R.co k).2.2 _).1, ((R.w648953 _ (R.co k).1).2 j).2]
theorem w787532 : ∃ s ∈ T, ∀ i, ∃ p : K[X], R.π i = aeval (ad L K s) p := by
  classical
  let β : Option (Fin R.m) → Module.Dual K (w295602 n K) := fun o => o.elim 0 R.α
  have a0 (i) : ∃ s ∈ T, R.α i s ≠ 0 := ⟨_, (R.co i).1, by rw [((R.co i).2.2 i).1, (R.co i).2.1]; norm_num⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Option (Fin R.m) × Option (Fin R.m) // p.1 ≠ p.2} => β p.1.1 - β p.1.2) (by
      rintro ⟨⟨_ | i, _ | j⟩, e⟩
      · exact absurd rfl e
      · simpa [β] using a0 j
      · simpa [β] using a0 i
      · by_contra c
        exact e (congrArg some (R.inj i j fun s m => sub_eq_zero.1 (by_contra fun z => c ⟨s, m, z⟩))))
  have j : Set.InjOn (β · s) (Finset.univ : Finset (Option (Fin R.m))) := fun x _ y _ e => by_contra fun n => h ⟨(x, y), n⟩ (sub_eq_zero.2 e)
  refine ⟨s, m, fun i => ⟨Lagrange.interpolate Finset.univ (β · s) fun o => if o = some i then 1 else 0, w915545 R (fun y p => ?_) fun k => ?_⟩⟩
  · rw [v089970 (μ := β none s) (((R.w648953 s m).1 y p).trans (zero_smul K y).symm), Lagrange.eval_interpolate_at_node _ j (Finset.mem_univ _),
      (R.w314679 i).2.2.2 y p, if_neg (by simp), zero_smul]
  · rw [v089970 (μ := β (some k) s) ((R.w648953 s m).2 k).1, Lagrange.eval_interpolate_at_node _ j (Finset.mem_univ _)]
    by_cases e : k = i
    · rw [e, if_pos rfl, one_smul, (R.w314679 i).2.1]
    · rw [if_neg (by simpa using e), zero_smul, (R.w314679 k).2.2.1 i (Ne.symm e)]
theorem w992724 {A : w427199 n K} (h : ∀ s ∈ T, A * ad L K s = ad L K s * A) (i : Fin R.m) :
    A * R.π i = R.π i * A ∧ ∃ t : K, A *ᵥ R.z i = t • R.z i := by
  obtain ⟨s, m, e⟩ := w787532 R
  obtain ⟨p, e⟩ := e i
  have c : A * R.π i = R.π i * A := e ▸ w731930 (h s m) p
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec (A *ᵥ R.z i)).2 i)
  exact ⟨c, t, by rw [ht, mulVec_mulVec, ← c, ← mulVec_mulVec, (R.w314679 i).2.1]⟩
theorem w238996 {V : Submodule K (w295602 n K)} (h : ∀ s ∈ T, ∀ y ∈ V, ad L K s *ᵥ y ∈ V) {y : w295602 n K} (m : y ∈ V) (i : Fin R.m) :
    R.π i *ᵥ y = 0 ∨ R.z i ∈ V := by
  obtain ⟨s, ms, e⟩ := w787532 R
  obtain ⟨p, e⟩ := e i
  have : ∀ y ∈ V, aeval (ad L K s) p *ᵥ y ∈ V := by
    refine Polynomial.induction_on p (fun a y m => ?_) (fun p q hp hq y m => ?_) (fun k a ih y m => ?_)
    · simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using V.smul_mem a m
    · rw [map_add, add_mulVec]; exact add_mem (hp y m) (hq y m)
    · rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec]; exact ih _ (h s ms y m)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
  replace this := this y m
  rw [← e, ← ht] at this
  exact (em (t = 0)).imp (fun z => by rw [← ht, z, zero_smul]) fun z => (V.smul_mem_iff z).1 this
theorem w758990 (ν : Fin R.m → ℤ) {u : K} (u0 : u ≠ 0) : ∃ t ∈ G L K, (∀ s ∈ T, t.1 *ᵥ s = s) ∧
    ∀ j, t.1 *ᵥ R.z j = u ^ (ν ⬝ᵥ (R.A · j)) • R.z j := by
  have m : ∑ k, (ν k : K) • R.c k ∈ T := sum_mem fun k _ => T.smul_mem _ (R.co k).1
  have p (s) (a : s ∈ T) : s ∈ wt L (∑ k, (ν k : K) • R.c k) 0 := w839319.2 (by rw [(R.w648953 _ m).1 s a, Int.cast_zero, zero_smul])
  have r (j) : R.z j ∈ wt L (∑ k, (ν k : K) • R.c k) (ν ⬝ᵥ (R.A · j)) := w839319.2 (by
    rw [((R.w648953 _ m).2 j).1]; simp [dotProduct, w288919.c, ((R.co _).2.2 j).1])
  obtain ⟨t, a, b, -⟩ := tor (c := Finset.univ.sup fun j => (ν ⬝ᵥ (R.A · j)).natAbs) (top_unique fun y _ => w395087 R
    (fun s a => le_biSup (s := Set.Icc _ _) (wt L _) (i := 0) (by simp) (p s a)) fun j => .inr (le_biSup (s := Set.Icc _ _) (wt L _) (by
      have := Finset.le_sup (f := fun j => (ν ⬝ᵥ (R.A · j)).natAbs) (Finset.mem_univ j)
      constructor <;> omega) (r j))) u0
  exact ⟨t, a, fun s c => by rw [b 0 s (p s c), zpow_zero, one_smul], fun j => b _ _ (r j)⟩
theorem w331089 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) (i : Fin R.m) : ∃ ε ∈ w481399 L K, ε *ᵥ R.z i = R.z i ∧ ε *ᵥ R.z (R.w571971 i) = R.z (R.w571971 i) ∧
    ∀ ω ∈ w481399 L K, ∀ t : K, ω *ᵥ R.z i = t • R.z i → ε * ω = t • ε := by
  obtain ⟨ε, ⟨c, e⟩, w544947⟩ := exists_minimalFor_of_wellFoundedLT (fun ω => ω ∈ w481399 L K ∧ ω *ᵥ R.z i = R.z i)
    (fun ω => {j | ω *ᵥ R.z j ≠ 0}) ⟨1, fun x => Commute.one_left _, one_mulVec _⟩
  have χ {ω} (h : ω ∈ w481399 L K) (j) := (w992724 R (fun s _ => h s) j).2
  refine ⟨ε, c, e, ?_, fun ω h t ht => ?_⟩
  · obtain ⟨t, ht⟩ := χ c (R.w571971 i)
    have := congrArg (fun A => R.α i (A *ᵥ R.z (R.w571971 i))) ((w061318 c (R.z i)).trans (c _))
    simp only [e, ← mulVec_mulVec, ht, mulVec_smul, map_smul, ((R.co i).2.2 i).1, (R.co i).2.1, smul_eq_mul] at this
    rw [ht, show t = 1 by push_cast at this; linear_combination -this / 2, one_smul]
  have z (u : K) : ε * ω - u • ε ∈ w481399 L K := fun x => Commute.sub_left (Commute.mul_left (c x) (h x)) (Commute.smul_left (c x) u)
  have w (u : K) (k) (s : K) (p : ω *ᵥ R.z k = s • R.z k) : (ε * ω - u • ε) *ᵥ R.z k = (s - u) • ε *ᵥ R.z k := by
    rw [sub_mulVec, ← mulVec_mulVec, p, mulVec_smul, smul_mulVec, sub_smul]
  have k (j) : (ε * ω - t • ε) *ᵥ R.z j = 0 := by
    obtain ⟨u, hu⟩ := χ h j
    rw [w t j u hu]
    refine smul_eq_zero.2 ((em (t - u = 0)).imp (fun n => by rw [sub_eq_zero.1 n, sub_self]) fun n => by_contra fun m => ?_)
    refine w544947 (j := (t - u)⁻¹ • (ε * ω - u • ε)) ⟨fun x => Commute.smul_left (z u x) _, ?_⟩ (fun k p q => p ?_) m ?_
    · rw [smul_mulVec, w u i t ht, e, smul_smul, inv_mul_cancel₀ n, one_smul]
    · obtain ⟨s, hs⟩ := χ h k
      rw [smul_mulVec, w u k s hs, q, smul_zero, smul_zero]
    · rw [smul_mulVec, w u j u hu, sub_self, zero_smul, smul_zero]
  refine sub_eq_zero.1 (w915545 R (fun s m => (w581521.L.w128633 w513829 ?_).trans (zero_mulVec s).symm) fun j => (k j).trans (zero_mulVec _).symm)
  rw [w061318 (z t)]
  exact w915545 R (fun y p => by rw [← mulVec_mulVec, (R.w648953 s m).1 y p, mulVec_zero, zero_mulVec]) fun j => by
    rw [← mulVec_mulVec, ((R.w648953 s m).2 j).1, mulVec_smul, k, smul_zero, zero_mulVec]
end w581521.w608183.w421579
