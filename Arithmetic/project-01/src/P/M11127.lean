import Mathlib
set_option autoImplicit false

noncomputable section
namespace w249175.P.w705450
open Module Submodule Matrix

theorem w755921 (n : ℤ) : (n : ℝ) ≠ 1 / 2 := fun h => by
  have : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by rw [h]; norm_num)
  omega
theorem w012600 {c : ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f 1 = 0 ∨ f 1 = 1 → ∃ n : ℤ, (n : ℝ) = f c) : ∃ n : ℤ, (n : ℝ) = c := by
  by_cases m : c ∈ span ℚ {(1 : ℝ)}
  · obtain ⟨q, rfl⟩ := mem_span_singleton.1 m
    obtain ⟨f, e⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
    simpa [e] using (h f (.inr e)).imp fun n u => u.trans (congrArg _ (map_smul f q 1))
  · obtain ⟨f, a, b⟩ := exists_dual_map_eq_bot_of_notMem m inferInstance
    have z : f 1 = 0 := b.le (mem_map_of_mem (mem_span_singleton_self _))
    obtain ⟨n, e⟩ := h ((2 * f c)⁻¹ • f) (.inl (by simp [z]))
    refine (w755921 n (e.trans ?_)).elim
    rw [LinearMap.smul_apply, smul_eq_mul, show (2 * f c)⁻¹ * f c = 1 / 2 by field_simp]
    norm_num

section
variable {E E' ι ι' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] [Fintype ι] [Fintype ι'] {Λ : AddSubgroup E} {Λ' : AddSubgroup E'}
  (b : Basis ι ℝ E) (hb : ∀ z, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr z i)
include hb
theorem v224228 (f : ℝ →ₗ[ℚ] ℚ) : ∃ T : E →+ E, (∀ z j, b.repr (T z) j = f (b.repr z j)) ∧ ∀ (r : ℝ), ∀ l ∈ Λ, T (r • l) = (f r : ℝ) • l := by
  have e : ∀ z j, b.repr (b.equivFun.symm fun j => (f (b.repr z j) : ℝ)) j = f (b.repr z j) := fun z j => congrFun (b.equivFun.apply_symm_apply _) j
  refine ⟨AddMonoidHom.mk' (fun z => b.equivFun.symm fun j => (f (b.repr z j) : ℝ)) fun z w => b.ext_elem fun j => by
    rw [map_add b.repr (b.equivFun.symm _), Finsupp.add_apply, e, e, e, map_add, Finsupp.add_apply, map_add, Rat.cast_add], e, fun r l m => b.ext_elem fun j => (e _ j).trans ?_⟩
  obtain ⟨n, q⟩ := (hb l).1 m j
  rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ← q, smul_eq_mul, smul_eq_mul, mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, Rat.cast_mul,
    Rat.cast_intCast, mul_comm]

theorem v834982 (b' : Basis ι' ℝ E') (hb' : ∀ z, z ∈ Λ' ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b'.repr z i) (U : Submodule ℝ (E × E'))
    (rat : ∀ w ∈ U, w ∈ span ℝ {w | w ∈ U ∧ w.1 ∈ Λ ∧ w.2 ∈ Λ'}) (K : ∀ l ∈ Λ, ∀ z, (l, z) ∈ U → ∀ m : ℕ, m ≠ 0 → m • z ∈ Λ' → z ∈ Λ') :
    (∀ l ∈ Λ, ∀ z, (l, z) ∈ U → z ∈ Λ') ∧ ∀ z, (0, z) ∈ U → z = 0 := by
  have k : ∀ l ∈ Λ, ∀ z, (l, z) ∈ U → z ∈ Λ' := fun l m z u => (hb' z).2 fun j => w012600 fun f o => by
    obtain ⟨T, -, t⟩ := v224228 b hb f
    obtain ⟨T', s', t'⟩ := v224228 b' hb' f
    have a : ∀ r : ℝ, (T (r • l), T' (r • z)) ∈ U := span_induction (p := fun w _ => ∀ r : ℝ, (T (r • w.1), T' (r • w.2)) ∈ U)
      (fun w q r => by rw [t r _ q.2.1, t' r _ q.2.2]; exact U.smul_mem _ q.1) (fun r => by simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, map_zero]; exact U.zero_mem)
      (fun v w _ _ p q r => by simpa using U.add_mem (p r) (q r)) (fun c w _ p r => by simpa [smul_smul] using p (r * c)) (rat _ u)
    have c := a 1
    rw [t 1 l m, one_smul] at c
    rw [← s']
    refine (hb' _).1 (K _ (by rcases o with o | o <;> simp [o, m]) _ c (∏ i, (f (b'.repr z i)).den) (Finset.prod_ne_zero_iff.2 fun i _ => Rat.den_nz _)
      ((hb' _).2 fun i => ?_)) j
    obtain ⟨d, e⟩ := Finset.dvd_prod_of_mem (fun i => (f (b'.repr z i)).den) (Finset.mem_univ i)
    refine ⟨d * (f (b'.repr z i)).num, ?_⟩
    rw [e, map_nsmul, Finsupp.smul_apply, s', nsmul_eq_mul, Rat.cast_def]
    push_cast
    field_simp
  refine ⟨k, fun z u => b'.ext_elem fun j => by_contra fun n => ?_⟩
  rw [map_zero, Finsupp.zero_apply] at n
  obtain ⟨q, e⟩ := (hb' _).1 (k 0 Λ.zero_mem ((2 * b'.repr z j)⁻¹ • z) (by simpa using U.smul_mem (2 * b'.repr z j)⁻¹ u)) j
  refine w755921 q (e.trans ?_)
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  field_simp
end

theorem v987712 (g g' : ℕ) : ∃ A : ((Fin g → ℂ) × (Fin g' → ℂ)) ≃ₗ[ℂ] (Fin (g + g') → ℂ), ∀ w, A w = Fin.append w.1 w.2 :=
  ⟨{ Fin.appendEquiv g g' with
      map_add' := fun v w => funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i
      map_smul' := fun c w => funext fun i => Fin.addCases (fun i => by simp) (fun i => by simp) i }, fun _ => rfl⟩

theorem v076777 {g g' : ℕ} {G ι ι' : Type} [AddCommGroup G] [Fintype ι] [Fintype ι'] {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {u' : AddSubgroup ((Fin g' → ℂ) × G)} (b : Basis ι ℝ (Fin g → ℂ)) (hb : ∀ z, z ∈ Λ ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b.repr z i)
    (b' : Basis ι' ℝ (Fin g' → ℂ)) (hb' : ∀ z, z ∈ Λ' ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = b'.repr z i) (on : ∀ a, ∃ z, (z, a) ∈ u) (w937026 : ∀ a, ∃ z, (z, a) ∈ u')
    (k : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (k' : (∀ z, (z, 0) ∈ u' ↔ z ∈ Λ') ∧ ∀ a, (0, a) ∈ u' → a = 0) (tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ' → ∃ a, (z, a) ∈ u')
    {Λ₂ : AddSubgroup (Fin (g + g') → ℂ)} {w188269 : AddSubgroup ((Fin (g + g') → ℂ) × G × G)}
    (hp : ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧ ∀ p, (Fin.append z z', p) ∈ w188269 ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u') (Γ : AddSubgroup G)
    (Y : AddSubgroup (G × G)) (w492105 : ∀ a ∈ Γ, (a, a) ∈ Y) (w776711 : ∀ c, (0, c) ∈ Y → IsOfFinAddOrder c → c = 0) (U : Submodule ℂ (Fin (g + g') → ℂ)) {n : ℕ}
    (n0 : n ≠ 0) (rat : ∀ z ∈ U, z ∈ span ℝ (U ∩ Λ₂ : Set _)) (hU : ∀ z p, (z, p) ∈ w188269 → z ∈ U → p ∈ Y)
    (hΓ : ∀ z, ∀ a ∈ Γ, (z, (a, a)) ∈ w188269 → ∃ l ∈ Λ₂, n • z - l ∈ U)
    (sub : ∀ V : Submodule ℂ (Fin g → ℂ), (∀ z ∈ V, z ∈ span ℝ (V ∩ Λ : Set _)) → (∀ a ∈ Γ, ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ V) → V = ⊤) :
    ∃ N : Matrix (Fin g') (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u' := by
  obtain ⟨A, hA⟩ := v987712 g g'
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ ((Fin g → ℂ) × (Fin g' → ℂ)), ∀ w, w ∈ V ↔ A w ∈ U := ⟨U.comap A.toLinearMap, fun _ => Iff.rfl⟩
  have w022064 : ∀ w ∈ V, w ∈ span ℝ {w | w ∈ V ∧ w.1 ∈ Λ ∧ w.2 ∈ Λ'} := fun w m => by
    have := apply_mem_span_image_of_mem_span (A.symm.toLinearMap.restrictScalars ℝ) (rat _ ((hV w).1 m))
    refine span_mono ?_ ((A.symm_apply_apply w).subst (motive := (· ∈ _)) this)
    rintro _ ⟨z, q, rfl⟩
    obtain ⟨v, rfl⟩ := A.surjective z
    exact (A.symm_apply_apply v).symm.subst (motive := fun w => w ∈ V ∧ w.1 ∈ Λ ∧ w.2 ∈ Λ') ⟨(hV v).2 q.1, (hp _ _).1.1 (hA v ▸ q.2)⟩
  have kill : ∀ z a, (z, a) ∈ u → (a, a) ∈ Y → ∀ z' w, (z', a) ∈ u' → (z, w) ∈ V → ∀ m : ℕ, m ≠ 0 → m • (w - z') ∈ Λ' → (w, a) ∈ u' := fun z a p d z' w q v m m0 r => by
    obtain ⟨c, t⟩ := tor _ m m0 r
    have s : (w, a + c) ∈ u' := by simpa using u'.add_mem q t
    have y := Y.sub_mem (hU _ (a, a + c) (((hp z w).2 _).2 ⟨p, s⟩) (hA (z, w) ▸ (hV _).1 v)) d
    rwa [w776711 c (by simpa using y) (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero m0,
      k'.2 _ (by simpa using u'.sub_mem (u'.nsmul_mem t m) ((k'.1 _).2 r))⟩), add_zero] at s
  obtain ⟨w802905, w538570⟩ := v834982 b hb b' hb' (V.restrictScalars ℝ) w022064 fun l m z v j w271445 r =>
    (k'.1 z).1 (kill l 0 ((k l).2 m) Y.zero_mem 0 z u'.zero_mem v j w271445 (by rwa [sub_zero]))
  have dg : ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ z', (z', a) ∈ u' ∧ ∃ l ∈ Λ, ∃ l' ∈ Λ', (n • z - l, n • z' - l') ∈ V := fun z a m p => by
    obtain ⟨z', q⟩ := w937026 a
    obtain ⟨l, r, s⟩ := hΓ _ a m (((hp z z').2 (a, a)).2 ⟨p, q⟩)
    obtain ⟨l, rfl⟩ := A.surjective l
    have r' := (hp _ _).1.1 (hA l ▸ r)
    refine ⟨z', q, _, r'.1, _, r'.2, (hV (n • (z, z') - l)).2 ?_⟩
    rwa [map_sub, map_nsmul, hA (z, z')]
  have top := sub (V.map (LinearMap.fst ℂ _ _)) (by
    rintro _ ⟨w, m, rfl⟩
    refine span_mono ?_ (apply_mem_span_image_of_mem_span (LinearMap.fst ℝ _ _) (w022064 w m))
    rintro _ ⟨v, q, rfl⟩
    exact ⟨⟨v, q.1, rfl⟩, q.2.1⟩) fun a m => by
    obtain ⟨z, p⟩ := on a
    obtain ⟨_, -, l, r, _, -, s⟩ := dg z a m p
    exact ⟨z, l, r, p, _, s, rfl⟩
  obtain ⟨f, rfl⟩ := V.exists_eq_graph ⟨fun v w e => Subtype.ext (Prod.ext e (sub_eq_zero.1 (w538570 _ (by
    have := V.sub_mem v.2 w.2
    rwa [Prod.sub_def, show v.1.1 - w.1.1 = 0 from sub_eq_zero.2 e] at this)))), fun z => let ⟨w, m, e⟩ := top.ge (mem_top (x := z)); ⟨⟨w, m⟩, e⟩⟩
  refine ⟨LinearMap.toMatrix' f, fun l m => ?_, fun z a m p => ?_⟩ <;> rw [LinearMap.toMatrix'_mulVec]
  · exact w802905 l m _ rfl
  · obtain ⟨z', q, l, r, l', r', s⟩ := dg z a m p
    refine kill z a p (w492105 a m) z' _ q rfl n n0 ?_
    have e : n • z' - l' = n • f z - f l := (show _ = f _ from s).trans (by rw [map_sub, map_nsmul])
    rw [show n • (f z - z') = f l - l' by rw [smul_sub, sub_eq_iff_eq_add.1 e]; abel]
    exact Λ'.sub_mem (w802905 l r _ rfl) r'

end w249175.P.w705450
