import P.M51722
set_option autoImplicit false

noncomputable section
namespace w675311.B.w658096
open Set w341306.w803503
variable {k E ι : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} {A : Subalgebra k E}

theorem v791575 (q : PrimeSpectrum A) {z : E} (h : z ∈ w797567 q) : ∃ c : k, (z + algebraMap k E c)⁻¹ ∈ w797567 q := by
  obtain ⟨s, s0, m⟩ := h
  have i : ∀ (w : E) (m : (s : E) * w ∈ A), (⟨_, m⟩ : A) ∉ q.asIdeal → w⁻¹ ∈ w797567 q := fun w m n => ⟨⟨_, m⟩, n, by
    rcases eq_or_ne w 0 with rfl | o
    · simp
    · simp [o]⟩
  by_cases n : (⟨_, m⟩ : A) ∈ q.asIdeal
  · refine ⟨1, i _ (by rw [map_one, mul_add, mul_one]; exact add_mem m s.2) fun t => s0 ?_⟩
    have := sub_mem t n
    rwa [show (⟨_, _⟩ - ⟨_, m⟩ : A) = s from Subtype.ext (by simp [mul_add])] at this
  · exact ⟨0, by rw [map_zero, add_zero]; exact i z m n⟩
def w585939 (δ : Fin p → Derivation k E E) (γ : ι → E) (A : Subalgebra k E) (σ : E) : Prop := ∃ (z : Fin p → E) (D : Fin p → Derivation k E E), (Matrix.of fun a b => δ a (z b)).det ≠ 0 ∧
  (∀ a b, D a (z b) = if a = b then 1 else 0) ∧ ∀ i, σ * z i ∈ A ∧ σ * (z i)⁻¹ ∈ A ∧ ∀ l, σ * D i (γ l) ∈ A
theorem w305471 [Finite ι] {γ : ι → E} (hA : ∀ l, γ l ∈ A) (fr : ∀ D : Derivation k E E, (∀ l, D (γ l) = 0) → ∀ w, D w = 0) {τ z : Fin p → E}
    {δ : Fin p → Derivation k E E} (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (q : PrimeSpectrum A) (hz : ∀ i, z i ∈ w797567 q)
    (sp : ∀ w ∈ w797567 q, ∃ c : Fin p → E, (∀ i, c i ∈ w797567 q) ∧ KaehlerDifferential.D k E w = ∑ i, c i • KaehlerDifferential.D k E (z i)) : ∃ σ : A, σ ∉ q.asIdeal ∧ w585939 δ γ A σ := by
  have w609610 : ∀ w ∈ w797567 q, ∃ c : Fin p → E, (∀ i, c i ∈ w797567 q) ∧ ∀ D : Derivation k E E, D w = ∑ i, c i * D (z i) := fun w m => (sp w m).imp fun c h => ⟨h.1, fun D => by
    simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using congrArg D.liftKaehlerDifferential h.2⟩
  have am : ∀ a ∈ A, a ∈ w797567 q := fun a m => ⟨1, q.2.one_notMem, mul_mem (one_mem A) m⟩
  have kl : ∀ D : Derivation k E E, (∀ j, D (z j) = 0) → ∀ w, D w = 0 := fun D o => fr D fun l => let ⟨c, _, h⟩ := w609610 _ (am _ (hA l)); by simp [h, o]
  obtain ⟨d, hd⟩ := v757872 (z := z) hδ kl
  choose c hc using fun i => v791575 q (hz i)
  have e : ∀ (D : Derivation k E E) i, D (z i + algebraMap k E (c i)) = D (z i) := fun D i => by rw [map_add, D.map_algebraMap, add_zero]
  obtain ⟨σ, s0, s⟩ := den q (y := fun l : Fin p × Option (Option ι) => l.2.elim (z l.1 + algebraMap k E (c l.1)) (·.elim (z l.1 + algebraMap k E (c l.1))⁻¹ fun j => d l.1 (γ j))) fun l => by
    rcases l with ⟨i, _ | _ | j⟩
    · exact (add_mem (hz i) (am _ (A.algebraMap_mem _)) : _ ∈ w797567 q)
    · exact hc i
    · obtain ⟨c, a, h⟩ := w609610 _ (am _ (hA j))
      have : d i (γ j) ∈ w797567 q := by simpa [h, hd] using a i
      exact this
  refine ⟨σ, s0, fun i => z i + algebraMap k E (c i), d, fun o => ?_, fun a b => by simp only [e, hd, eq_comm], fun i => ⟨s (i, none), s (i, .some none), fun l => s (i, .some (.some l))⟩⟩
  obtain ⟨v, v0, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 o
  have f : ∀ w, (∑ a, v a • δ a) w = ∑ a, v a * δ a w := fun w =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun a => v a • δ a) Finset.univ) w).trans (Finset.sum_apply _ _ _)
  exact v0 (funext fun b => by simpa [f, hδ] using kl (∑ a, v a • δ a) (fun j => (e _ j).symm.trans ((f _).trans (congrFun h j))) (τ b))
theorem w374330 (D : Derivation k E E) {S : Set E} {B : Subalgebra k E} (s : Algebra.adjoin k S ≤ B) (h : ∀ a ∈ S, D a ∈ B) : ∀ a ∈ Algebra.adjoin k S, D a ∈ B := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem _ t => exact h _ t
  | algebraMap c => exact (D.map_algebraMap c).symm ▸ zero_mem B
  | add x y u v a b => exact (map_add D x y).symm ▸ add_mem a b
  | mul x y u v a b => exact (D.leibniz x y).symm ▸ add_mem (mul_mem (s u) b) (mul_mem (s v) a)
theorem ring {γ : ι → E} (hA : A = Algebra.adjoin k (range γ)) {σ e : E} (s0 : σ ≠ 0) (m : σ ∈ A) (m' : e ∈ A) {B : Subalgebra k E} (hB : B = Algebra.adjoin k (range γ ∪ {σ⁻¹, e⁻¹})) :
    A ≤ B ∧ e⁻¹ ∈ B ∧ (∀ w, σ * w ∈ A → w ∈ B) ∧ ∀ D : Derivation k E E, (∀ l, σ * D (γ l) ∈ A) → ∀ a ∈ B, D a ∈ B := by
  subst hA hB
  have le := Algebra.adjoin_mono (R := k) (subset_union_left (s := range γ) (t := {σ⁻¹, e⁻¹}))
  have i : σ⁻¹ ∈ Algebra.adjoin k (range γ ∪ {σ⁻¹, e⁻¹}) := Algebra.subset_adjoin (.inr (.inl rfl))
  have j : e⁻¹ ∈ Algebra.adjoin k (range γ ∪ {σ⁻¹, e⁻¹}) := Algebra.subset_adjoin (.inr (.inr rfl))
  have w : ∀ w, σ * w ∈ Algebra.adjoin k (range γ) → w ∈ Algebra.adjoin k (range γ ∪ {σ⁻¹, e⁻¹}) := fun w h => inv_mul_cancel_left₀ s0 w ▸ mul_mem i (le h)
  refine ⟨le, j, w, fun D h => ?_⟩
  have a := w374330 D le (forall_mem_range.2 fun l => w _ (h l))
  refine w374330 D le_rfl ?_
  rintro u (t | rfl | rfl)
  · exact a u (Algebra.subset_adjoin t)
  · rw [D.leibniz_inv]
    exact mul_mem (neg_mem (pow_mem i 2)) (a _ m)
  · rw [D.leibniz_inv]
    exact mul_mem (neg_mem (pow_mem j 2)) (a _ m')
theorem v317341 {T : Set E} (t : T.Finite) (s : IntermediateField.adjoin k T = ⊤) : ∃ (M : ℕ) (x : Fin (M + 1) → E), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧
    IntermediateField.adjoin k (range x) = ⊤ ∧ (∀ a ∈ T, a ≠ 0 → a ∈ range x) ∧ ∀ b, x b = 1 ∨ x b ∈ T := by
  obtain ⟨M, y, -, e⟩ := (t.diff (t := {0})).fin_param
  have m : ∀ a ∈ T, a ≠ 0 → a ∈ range (Fin.cons 1 y : Fin (M + 1) → E) := fun a u v => let ⟨i, w⟩ := e.ge ⟨u, v⟩; ⟨i.succ, w⟩
  exact ⟨M, Fin.cons 1 y, rfl, Fin.cases one_ne_zero fun i => (e.le ⟨i, rfl⟩).2, eq_top_iff.2 (s.ge.trans (IntermediateField.adjoin_le_iff.2 fun a u =>
    (eq_or_ne a 0).elim (fun z => z ▸ zero_mem _) fun z => IntermediateField.subset_adjoin _ _ (m a u z))), m, Fin.cases (.inl rfl) fun i => .inr (e.le ⟨i, rfl⟩).1⟩
theorem v121055 {S : Set E} (O : ValuationSubring E) (o : ∀ c, algebraMap k E c ∈ O) (h : S ⊆ O) : ∀ a ∈ Algebra.adjoin k S, a ∈ O := fun a m => by
  induction m using Algebra.adjoin_induction with
  | mem _ t => exact h t
  | algebraMap c => exact o c
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
end w675311.B.w658096
