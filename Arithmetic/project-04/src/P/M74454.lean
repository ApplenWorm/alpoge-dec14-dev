import P.M25323
set_option autoImplicit false

namespace w740347.w821864.w138145
open w740347.w196953 hiding w682062 w696482 v035323 v824674 w914087 w705646 w972588 w830746 w767388 w385141 w714109 w538605 w026662 w602770 v579169 w307622 w368206 w579552
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* w452652 W := IsLocalRing.residue W
theorem w888401 (h : a ∈ W) : w398963 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem w270741 (h : a ∉ W) : w398963 W a = 0 := dif_neg h
theorem w360410 : w398963 W 0 = 0 := (w888401 (zero_mem W)).trans (map_zero (ρ W))
theorem w499298 : w398963 W 1 = 1 := (w888401 (one_mem W)).trans (map_one (ρ W))
theorem w571952 (ha : a ∈ W) (hb : b ∈ W) : w398963 W (a + b) = w398963 W a + w398963 W b := by
  rw [w888401 ha, w888401 hb, w888401 (add_mem ha hb), ← map_add]; rfl
theorem w332196 (ha : a ∈ W) (hb : b ∈ W) : w398963 W (a - b) = w398963 W a - w398963 W b := by
  rw [w888401 ha, w888401 hb, w888401 (sub_mem ha hb), ← map_sub]; rfl
theorem w485818 (ha : a ∈ W) (hb : b ∈ W) : w398963 W (a * b) = w398963 W a * w398963 W b := by
  rw [w888401 ha, w888401 hb, w888401 (mul_mem ha hb), ← map_mul]; rfl
theorem w606341 (ha : a ∈ W) (n : ℕ) : w398963 W (a ^ n) = w398963 W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, w499298]
  | succ n ih => rw [pow_succ, pow_succ, w485818 (pow_mem ha n) ha, ih]
theorem w771547 (n : ℕ) : w398963 W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, w360410]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, w571952 (natCast_mem W n) (one_mem W), ih, w499298]
theorem w463196 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : w398963 W (∑ i ∈ s, f i) = ∑ i ∈ s, w398963 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w360410
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, w571952 (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem w364730 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : w398963 W (∏ i ∈ s, f i) = ∏ i ∈ s, w398963 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact w499298
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, w485818 (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem w806458 (x : w452652 W) : ∃ a ∈ W, w398963 W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (w888401 y.2).trans e⟩
theorem w603985 (h : a ∈ W) : w398963 W a = 0 ↔ W.valuation a < 1 := by
  rw [w888401 h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem w527494 (h : w398963 W a ≠ 0) : a ∈ W := by_contra fun n => h (w270741 n)
theorem w271877 (h : w398963 W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (w527494 h)).eq_of_not_lt (mt (w603985 (w527494 h)).2 h)
theorem w267163 (h : w398963 W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ w360410)
theorem w243251 (h : w398963 W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, w271877 h, inv_one])
theorem v791575 (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : w398963 W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := w398963 W a⁻¹) (by rw [← w485818 h i, mul_inv_cancel₀ z, w499298])
theorem w772333 (h : w398963 W a ≠ 0) : w398963 W a⁻¹ = (w398963 W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← w485818 (w527494 h) (w243251 h), mul_inv_cancel₀ (w267163 h), w499298])
theorem w964449 [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : w398963 W M.det = (M.map (w398963 W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, w888401 M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (w888401 (h i j)).symm))
theorem v467982 (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, w398963 W a = 0 → w398963 W' (T a) = 0) :
    ∃ T' : w452652 W →+ w452652 W', ∀ a ∈ W, T' (w398963 W a) = w398963 W' (T a) := by
  choose s s1 s2 using w806458 (W := W)
  have k : ∀ a ∈ W, w398963 W' (T (s (w398963 W a))) = w398963 W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← w332196 (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [w332196 (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => w398963 W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [w571952 (s1 x) (s1 y), s2, s2, map_add, w571952 (h _ (s1 x)) (h _ (s1 y))] at this
theorem w589670 (α : K →+* K') (h : W'.comap α = W) : ∃ β, w139207 W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := v467982 (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    v791575 (fun y => w267163 n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact w243251 n)) z
  replace k : ∀ a ∈ W, T (w398963 W a) = w398963 W' (α a) := k
  have w456038 : T 1 = 1 := by rw [← w499298, k _ (one_mem W), map_one, w499298]
  have w475049 : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := w806458 x
    obtain ⟨y, hy, rfl⟩ := w806458 y
    rw [← w485818 hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, w485818 ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, w456038⟩, w475049⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [w270741 ha, w270741 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : w878349 W W'] {g : K'}
theorem w315637 (a : K) : algebraMap (w452652 W) (w452652 W') (w398963 W a) = w398963 W' (algebraMap K K' a) := o.w221899.2 a
theorem w885977 : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.w221899.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (w885977.2 h) k
theorem w894245 (h : a ∈ W) (k : g ∈ W') : w398963 W' (a • g) = w398963 W a • w398963 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, w315637, w485818 (w885977.2 h) k]
theorem w018642 {U : Submodule K K'} (h : g ∈ U) : w398963 W' g ∈ w199037 W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem w191726 {U U' : Submodule K K'} (h : U ≤ U') : w199037 W W' U ≤ w199037 W W' U' := Submodule.span_mono (Set.image_mono h)
theorem w557385 : w199037 W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := w806458 x; e ▸ w018642 trivial
variable (g : ι → K') (li : LinearIndependent (w452652 W) (w398963 W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem w484500 (i : ι) : g i ∈ W' := w527494 (li.ne_zero i)
theorem w602517 (h : ∀ i ∈ s, c i ∈ W) : w398963 W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, w398963 W (c i) • w398963 W' (g i) := by
  rw [w463196 _ _ fun i m => smul_mem' (h i m) (w484500 g li i)]
  exact Finset.sum_congr rfl fun i m => w894245 (h i m) (w484500 g li i)
theorem v418731 : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ w398963 W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ w398963 W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [w602517 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => w398963 W (c i / c j)) e j m
  rw [div_self z, w499298] at this
  exact one_ne_zero this
theorem v724479 (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := v418731 g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (w243251 u)
    rw [e, mul_inv_cancel_right₀ (w267163 u)] at this
    exact w885977.1 this
end
theorem w719260 {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [w878349 W W'] [w878349 W' W'']
    [w878349 W W''] (h : IsScalarTower K K' K'') : IsScalarTower (w452652 W) (w452652 W') (w452652 W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := w806458 x
  rw [w315637, w315637, w315637, ← IsScalarTower.algebraMap_apply]
theorem w916055 {𝒲 : w696482 𝕜} (r : v035323 𝒲) [Algebra 𝕜 K] [w682062 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in w727035, w398963 (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => v791575 z h.1 h.2
theorem w506339 : w682062 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end w740347.w821864.w138145
