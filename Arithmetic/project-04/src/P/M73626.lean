import Mathlib
set_option autoImplicit false

open Function Finset

namespace w803620.w793071
variable {Ω L I Λ : Type} [Field Ω] [Field L] {r : ℕ}

noncomputable def w601501 (p : I → Fin r → L) (s : Fin r → I) : L := (Matrix.of fun a b => p (s a) b).det

theorem w723057 [Algebra Ω L] [Fintype I] (p : I → Fin r → L) (o : Fin r)
    (h : LinearIndependent Ω fun J : I → Fin r => ∏ i, p i (J i)) (s : Fin r → I) (hs : Injective s) : w601501 p s ≠ 0 := by
  classical
  intro z
  have li := h.comp (fun σ : Equiv.Perm (Fin r) => extend s σ fun _ => o) fun σ τ e => Equiv.ext fun a => by
    have := congrFun e (s a)
    simpa only [hs.extend_apply] using this
  have e : ∀ σ : Equiv.Perm (Fin r), ∏ i, p i (extend s σ (fun _ => o) i) = (∏ a, p (s a) (σ a)) * ∏ i ∈ (univ.image s)ᶜ, p i o :=
    fun σ => by
      rw [← prod_mul_prod_compl (univ.image s), prod_image hs.injOn]
      simp only [hs.extend_apply]
      refine congrArg _ (prod_congr rfl fun i hi => ?_)
      rw [extend_apply' _ _ _ (by simpa using hi)]
  have := Fintype.linearIndependent_iff.1 li (fun σ => ((Equiv.Perm.sign σ : ℤ) : Ω)) (by
    rw [w601501, ← Matrix.det_transpose, Matrix.det_apply'] at z
    simp only [comp, e, Algebra.smul_def, map_intCast, ← mul_assoc, ← sum_mul]
    exact mul_eq_zero_of_left z _) 1
  simp at this

theorem w215508 {α β : Type} [DecidableEq α] {f : α → β} (hf : Injective f) {x : β} (hx : ∀ a, f a ≠ x) (a : α) :
    Injective (update f a x) := fun b c h => by
  by_cases hb : b = a <;> by_cases hc : c = a
  · rw [hb, hc]
  · rw [hb, update_self, update_of_ne hc] at h; exact absurd h.symm (hx c)
  · rw [hc, update_self, update_of_ne hb] at h; exact absurd h (hx b)
  · rw [update_of_ne hb, update_of_ne hc] at h; exact hf h

theorem w627130 (p : I → Fin r → L) (s : Fin r → I) (z : I) (b : Fin r) :
    ∑ a, p (s a) b * w601501 p (update s a z) = w601501 p s * p z b := by
  have := congrFun (Matrix.mulVec_cramer (Matrix.of fun a b => p (s a) b).transpose (p z)) b
  rw [Matrix.det_transpose] at this
  refine (sum_congr rfl fun a _ => ?_).trans this
  rw [Matrix.cramer_transpose_apply]
  refine congrArg _ (congrArg Matrix.det ?_)
  ext c d
  by_cases h : c = a
  · subst h; simp
  · simp [Matrix.updateRow_ne h, update_of_ne h]

variable [Fintype Λ] {p : Λ × Fin r → Fin r → L} (o : Fin r) (ne : ∀ s, Injective s → w601501 p s ≠ 0) {F : Subfield L}
  (hF : ∀ π : Equiv.Perm (Λ × Fin r), (∏ l, w601501 p fun a => π (l, a)) / (∏ l, w601501 p fun a => (l, a)) ∈ F)
include ne

theorem w573971 {Λ' : Type} (e : Λ' × Fin r → Λ × Fin r) (he : Injective e) (S : Finset Λ') : (∏ l ∈ S, w601501 p fun a => e (l, a)) ≠ 0 :=
  prod_ne_zero_iff.2 fun l _ => ne _ (he.comp (Prod.mk_right_injective l))

include o hF

theorem v121055 {Λ' : Type} [Fintype Λ'] (e : Λ' × Fin r → Λ × Fin r) (he : Injective e) (π : Equiv.Perm (Λ' × Fin r)) :
    (∏ l, w601501 p fun a => e (π (l, a))) / (∏ l, w601501 p fun a => e (l, a)) ∈ F := by
  classical
  obtain ⟨f⟩ : Nonempty (Λ' ↪ Λ) := Embedding.nonempty_of_card_le (by
    have := Fintype.card_le_of_injective e he
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    exact Nat.le_of_mul_le_mul_right this o.pos)
  let g := f.prodMap (Embedding.refl (Fin r))
  obtain ⟨ρ, hρ⟩ := Equiv.Perm.exists_extending_pair g e g.injective he
  have E : ∀ π : Equiv.Perm (Λ' × Fin r), (∏ l, w601501 p fun a => (ρ * π.viaEmbedding g) (l, a)) =
      (∏ l, w601501 p fun a => e (π (l, a))) * ∏ l ∈ (univ.map f)ᶜ, w601501 p fun a => ρ (l, a) := fun π => by
    rw [← prod_mul_prod_compl (univ.map f), prod_map]
    refine congrArg₂ _ (prod_congr rfl fun l _ => congrArg _ (funext fun a => ?_))
      (prod_congr rfl fun l hl => congrArg _ (funext fun a => ?_))
    · exact (congrArg ρ (π.viaEmbedding_apply g (l, a))).trans (hρ _)
    · refine congrArg ρ (π.viaEmbedding_apply_of_notMem g _ ?_)
      rintro ⟨x, hx⟩
      exact mem_compl.1 hl (mem_map.2 ⟨x.1, mem_univ _, congrArg Prod.fst hx⟩)
  have := div_mem (hF (ρ * π.viaEmbedding g)) (hF (ρ * (1 : Equiv.Perm (Λ' × Fin r)).viaEmbedding g))
  rwa [div_div_div_cancel_right₀ (w573971 ne (fun x => x) injective_id _), E, E,
    mul_div_mul_right _ _ (w573971 ne ρ ρ.injective _)] at this

theorem swap {s t : Fin r → Λ × Fin r} (hs : Injective s) (ht : Injective t) (d : ∀ a b, s a ≠ t b) (a : Fin r) :
    w601501 p (update s a (t o)) * w601501 p (update t o (s a)) / (w601501 p s * w601501 p t) ∈ F := by
  have := v121055 o ne hF (fun x : Bool × Fin r => cond x.1 s t x.2) (by
    rintro ⟨_ | _, b⟩ ⟨_ | _, c⟩ h
    exacts [congrArg _ (ht h), absurd h.symm (d _ _), absurd h (d _ _), congrArg _ (hs h)]) (Equiv.swap (true, a) (false, o))
  rw [Fintype.prod_bool, Fintype.prod_bool] at this
  convert this using 4
  · funext b
    by_cases h : b = a
    · rw [h, Equiv.swap_apply_left, update_self]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp), update_of_ne h]; rfl
  · funext b
    by_cases h : b = o
    · rw [h, Equiv.swap_apply_right, update_self]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h), update_of_ne h]; rfl
  · rfl
  · rfl

theorem v761929 (w905775 : 4 ≤ Fintype.card Λ) (e : Option (Fin r) ↪ Λ × Fin r) (T : Subfield L) (hT : ∀ i b, p (e i) b ∈ T) :
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ T) ∧
      ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ F) ∧ p z = c • A.mulVec ν := by
  classical
  let s : Fin r → Λ × Fin r := fun a => e (some a)
  have hs : Injective s := e.injective.comp (Option.some_injective _)
  have hs' := w215508 hs (x := e none) fun a h => Option.some_ne_none a (e.injective h)
  have ms : ∀ a b, ∃ i, e i = update s a (e none) b := fun a b => by
    rw [update_apply]; split_ifs; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  have s0 := ne s hs
  have w310890 := fun a => ne _ (hs' a)
  have w727161 : ∀ a, w601501 p (update s a (e none)) ∈ T := fun a => by
    rw [w601501, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    obtain ⟨i, hi⟩ := ms a (σ b)
    rw [Matrix.of_apply, ← hi]
    exact hT _ _
  refine ⟨(Matrix.of fun a b => p (s a) b).transpose * Matrix.diagonal fun a => w601501 p (update s a (e none)), ?_, fun a b => ?_,
    fun z => ?_⟩
  · rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero s0 (prod_ne_zero_iff.2 fun a _ => w310890 a)
  · rw [Matrix.mul_diagonal]
    exact mul_mem (hT _ _) (w727161 b)
  suffices ∃ w : L, w ≠ 0 ∧ ∀ a, w601501 p (update s a z) * w / w601501 p (update s a (e none)) ∈ F by
    obtain ⟨w, w579066, h⟩ := this
    refine ⟨(w601501 p s * w)⁻¹, _, h, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (mul_ne_zero s0 w579066), mul_right_comm, ← w627130, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.of_apply]
    rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ (w310890 a)]
  by_cases hz : ∃ i, e i = z
  · obtain ⟨_ | a₀, rfl⟩ := hz
    · exact ⟨1, one_ne_zero, fun a => by rw [mul_one, div_self (w310890 a)]; exact one_mem _⟩
    · refine ⟨w601501 p (update s a₀ (e none)) / w601501 p s, div_ne_zero (w310890 _) s0, fun a => ?_⟩
      by_cases h : a = a₀
      · rw [h, show update s a₀ (e (some a₀)) = s from update_eq_self _ _, mul_div_cancel₀ _ s0, div_self (w310890 _)]
        exact one_mem _
      · rw [show w601501 p (update s a (e (some a₀))) = 0 from Matrix.det_zero_of_row_eq h (funext fun b => by
          rw [Matrix.of_apply, Matrix.of_apply, update_self, update_of_ne (Ne.symm h)]), zero_mul, zero_div]
        exact zero_mem _
  obtain ⟨t, ht⟩ := Embedding.exists_of_card_le_finset (α := Fin r) (s := (insert z (univ.map e))ᶜ) (by
    have a1 := card_insert_le z (univ.map e)
    have a2 := Nat.mul_le_mul_right r w905775
    have a3 := o.pos
    rw [card_map, card_univ, Fintype.card_option, Fintype.card_fin] at a1
    rw [card_compl, Fintype.card_prod, Fintype.card_fin]
    omega)
  have ht' : ∀ a, t a ≠ z ∧ ∀ i, e i ≠ t a := fun a => And.symm (by simpa using ht ⟨a, rfl⟩)
  have w674330 := w215508 t.injective (fun a => (ht' a).1) o
  have w399631 := w215508 t.injective (fun a => ((ht' a).2 none).symm) o
  refine ⟨w601501 p (update t o (e none)) / w601501 p (update t o z), div_ne_zero (ne _ w399631) (ne _ w674330), fun a => ?_⟩
  have := swap o ne hF (hs' a) w674330 (fun b c h => by
    obtain ⟨i, hi⟩ := ms a b
    rw [← hi, update_apply] at h
    split_ifs at h
    exacts [hz ⟨i, h⟩, (ht' c).2 i h]) a
  rw [update_idem, update_idem, update_self, update_self] at this
  rwa [← mul_div_assoc, div_div, mul_comm (w601501 p (update t o z))]

end w803620.w793071
