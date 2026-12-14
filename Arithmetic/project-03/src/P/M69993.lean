module
public import P.M09545

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

variable (k F) in
def w365380 : Submodule F (v921748 k F → F) where
  carrier := {α | ∃ D, α ∈ w691908 D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - w269440 k f, fun P => by
        simpa [P.w719894 h, w042603, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [w523590 k F] in
theorem w267705 {D E : w385141 k F} {f : F} {α} (hf : f ∈ w169090 D) (h : α ∈ w691908 E) : f • α ∈ w691908 (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [w523590 k F] in
theorem w998826 {D E : w385141 k F} (h : D ≤ E) : w691908 D ≤ w691908 E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem w726293 (f : F) : (fun _ => f) ∈ w365380 k F := by
  simpa [Pi.smul_def] using (w365380 k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def w560085 (D : w385141 k F) : Submodule k (w365380 k F) :=
  (w691908 D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((w365380 k F).subtype.restrictScalars k)

theorem w058798 {D : w385141 k F} {α : w365380 k F} : α ∈ w560085 D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ w691908 D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem w051567 (D : w385141 k F) (P : v921748 k F) : ∃ e, w560085 (D + v749107 P) = w560085 D ⊔ k ∙ e ∧
    v750528 (D + v749107 P) = v750528 D + (if e ∈ w560085 D then 1 else 0) := by
  classical
  have w573381 : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.w622521.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ w691908 (D + v749107 P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, w573381]
      simp
    · simp [c]
  have sp : ∀ α ∈ w691908 (D + v749107 P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : v921748 k F → F) ∈ w691908 D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.w622521.2.2
        have := Q.w350113 (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, w573381, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, w573381, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + v749107 P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (w998826 le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (w058798.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := w058798.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (w058798.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := w456616 (D + v749107 P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := w058798.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (w916034 le) fun e => ?_))
    have : (fun _ => f) ∈ w691908 D := e.ge (by simpa using sub_mem he (w998826 le hf) : (fun _ => f) ∈ w691908 (D + v749107 P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ w691908 D) P
    rw [Pi.single_eq_same, w573381, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ w691908 D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (w058798.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem w874936 {D : w385141 k F} (h : (v750528 D : ℤ) + w236986 k F = D.degree + 1) : w560085 D = ⊤ := by
  have a : ∀ (l : Multiset (v921748 k F)), 0 ≤ (l.map v749107).sum ∧ w560085 (D + (l.map v749107).sum) = w560085 D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : w385141 k F) ≤ v749107 P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (v749107 P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := w051567 (D + (l.map v749107).sum) P
      have b := w320051 (le_add_of_nonneg_right ih.1) h
      have c := w320051 ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (v749107 P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := w043636 n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine w058798.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (v749107 ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using w998826 le_sup_right hE

theorem w776797 (D : w385141 k F) : FiniteDimensional k (w560085 D).dualAnnihilator ∧
    (v750528 D : ℤ) + w236986 k F = D.degree + 1 + finrank k (w560085 D).dualAnnihilator := by
  suffices h : FiniteDimensional k (w365380 k F ⧸ w560085 D) ∧
      (v750528 D : ℤ) + w236986 k F = D.degree + 1 + finrank k (w365380 k F ⧸ w560085 D) by
    have := h.1
    have e := (w560085 D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (v921748 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [w874936 this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + v749107 P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := w051567 D P
    have q := Submodule.quotientQuotientEquivQuotientSup (w560085 D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (w560085 D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (w560085 D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def w810203 (ω : Dual k (w365380 k F)) : F →ₗ[k] Dual k (w365380 k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem w523681 (ω : Dual k (w365380 k F)) (f : F) (α) : w810203 ω f α = ω (f • α) := rfl

theorem w281307 {ω : Dual k (w365380 k F)} {D : w385141 k F} : ω ∈ (w560085 D).dualAnnihilator ↔
    (∀ f, ω ⟨_, w726293 f⟩ = 0) ∧ ∀ α : w365380 k F, α.1 ∈ w691908 D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (w058798.2 ⟨f, by simp⟩), fun α a =>
    h _ (w058798.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := w058798.1 a
  simpa [h.1] using h.2 (α - ⟨_, w726293 f⟩) hf

theorem w712191 {ω : Dual k (w365380 k F)} {D B : w385141 k F} (h : ω ∈ (w560085 D).dualAnnihilator) {f : F}
    (hf : f ∈ w169090 B) : w810203 ω f ∈ (w560085 (D - B)).dualAnnihilator :=
  w281307.2 ⟨fun g => (w281307.1 h).1 (f * g), fun α a => (w281307.1 h).2 _
    (by simpa using w267705 hf a)⟩

theorem w919590 {ω : Dual k (w365380 k F)} (h : ω ≠ 0) : Function.Injective (w810203 ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [w523681, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem w813837 {ω ω' : Dual k (w365380 k F)} {D : w385141 k F} (h : ω ∈ (w560085 D).dualAnnihilator)
    (h' : ω' ∈ (w560085 D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, w810203 ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (v921748 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * w236986 k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((w810203 ω ∘ₗ (w169090 B).subtype).coprod (w810203 ω' ∘ₗ (w169090 B).subtype)).codRestrict
    (w560085 (D - B)).dualAnnihilator fun x => add_mem (w712191 h x.1.2) (w712191 h' x.2.2)
  obtain ⟨_, a⟩ := w776797 (D - B)
  have b := w199792 B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [v750528, w947708 (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, v750528] at a b ⊢
    omega))
  replace x₁ : w810203 ω x.1 + w810203 ω' x.2 = 0 := congrArg Subtype.val x₁
  have w586492 : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (w919590 h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, w523681, smul_inv_smul₀ w586492, smul_smul, LinearMap.zero_apply] at this
  rw [w523681, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem w613443 : ∃ (ω : (v921748 k F → F) →ₗ[k] k) (W : w385141 k F), w028951 ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (v921748 k F) := inferInstance
  obtain ⟨_, a⟩ := w776797 (Finsupp.single P (-2) : w385141 k F)
  rw [v750528, w947708 (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (w560085 (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := w394388 (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, w382937⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : w385141 k F, ω ∈ (w560085 D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [w874936 (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (w365380 k F).restrictScalars k) ω
  have e' : ∀ α : w365380 k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, w726293 f⟩).trans ((w281307.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((w281307.1 hW).2 _ (w998826 h a))⟩⟩
  refine le_sup_left.trans (w819055 le_sup_right (w382937 _ ⟨_, w281307.2 ⟨(w281307.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ w691908 D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (w281307.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem w028951.v599583 {ω : (v921748 k F → F) →ₗ[k] k} {W : w385141 k F} (h : w028951 ω W) : v410370 W := fun D => by
  let ω' : Dual k (w365380 k F) := ω ∘ₗ (w365380 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (w560085 E).dualAnnihilator ↔ E ≤ W := fun E => w281307.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (v921748 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + v749107 P)).1 (z ▸ zero_mem _) P
  rw [(w776797 D).2, v750528, (Submodule.equivMapOfInjective _ (w919590 n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := w813837 ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (w998826 (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | w085608
    · exact zero_mem _
    have := w712191 a ((w756711 (D := w269440 k f) (inv_ne_zero w085608)).2 (by
      rw [← w837436 (inv_ne_zero w085608) w085608, inv_mul_cancel₀ w085608, w823434.2 ⟨1, map_one _⟩]))
    rw [show w810203 (w810203 ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [w523681, w085608], m] at this
    rw [w756711 w085608, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using w712191 ((m W).2 le_rfl) hf

theorem v410370.v957260 {W : w385141 k F} (h : v410370 W) :
    W.degree = 2 * (w236986 k F : ℤ) - 2 ∧ v750528 W = w236986 k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, w629958, map_zero] at a
  rw [sub_self, w629958] at b
  omega

end w563048.V

end
