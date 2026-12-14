import Mathlib

noncomputable section

namespace w341306.w803503
open Set
variable {k E ι : Type} [Field k] [Field E] [Algebra k E] {p : ℕ} {A : Subalgebra k E}

theorem den (q : PrimeSpectrum A) [Finite ι] {y : ι → E} (h : ∀ l, ∃ s : A, s ∉ q.asIdeal ∧ (s : E) * y l ∈ A) : ∃ s : A, s ∉ q.asIdeal ∧ ∀ l, (s : E) * y l ∈ A := by
  classical
  have := Fintype.ofFinite ι
  choose s a b using h
  refine ⟨∏ l, s l, fun m => let ⟨l, _, u⟩ := Ideal.IsPrime.prod_mem_iff.1 m; a l u, fun l => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), MulMemClass.coe_mul, mul_assoc]
  exact mul_mem (SetLike.coe_mem _) (b l)
def w797567 (q : PrimeSpectrum A) : Subring E where
  carrier := {y | ∃ s : A, s ∉ q.asIdeal ∧ (s : E) * y ∈ A}
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, fun m => (q.2.mem_or_mem m).elim a c, by
    rw [MulMemClass.coe_mul, mul_mul_mul_comm]
    exact mul_mem b d⟩
  one_mem' := ⟨1, q.2.one_notMem, mul_mem (one_mem A) (one_mem A)⟩
  add_mem' := fun {x y} a b => let ⟨s, u, v⟩ := den q (y := ![x, y]) (Fin.forall_fin_two.2 ⟨a, b⟩); ⟨s, u, (mul_add (s : E) x y).symm ▸ add_mem (v 0) (v 1)⟩
  zero_mem' := ⟨1, q.2.one_notMem, mul_mem (one_mem A) (zero_mem A)⟩
  neg_mem' := fun {x} ⟨s, a, b⟩ => ⟨s, a, (mul_neg (s : E) x).symm ▸ neg_mem b⟩
theorem v407508 {x : ι → E} (w902116 : IntermediateField.adjoin k (range x) = ⊤) {o b : ι} (x0 : x o = 1) (w698452 : x b ≠ 0) (D : Derivation k E E) (h : ∀ i, D (x i / x b) = 0) (w : E) :
    D w = 0 := by
  induction w902116.ge (IntermediateField.mem_top (x := w)) using IntermediateField.adjoin_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    rw [show x i = x i / x b * (x o / x b)⁻¹ by rw [x0, one_div, inv_inv, div_mul_cancel₀ _ w698452], D.leibniz, D.leibniz_inv, h, h]
    simp
  | algebraMap c => exact D.map_algebraMap c
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | inv _ _ a => rw [D.leibniz_inv, a, smul_zero]
  | mul _ _ _ _ a b => rw [D.leibniz, a, b, smul_zero, smul_zero, add_zero]
theorem v757872 {τ z : Fin p → E} {δ : Fin p → Derivation k E E} (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (h : ∀ D : Derivation k E E, (∀ j, D (z j) = 0) → ∀ w, D w = 0) :
    ∃ d : Fin p → Derivation k E E, ∀ i j, d i (z j) = if j = i then 1 else 0 := by
  have e : ∀ (v : Fin p → E) w, (∑ a, v a • δ a) w = ∑ a, v a * δ a w := fun v w =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun a => v a • δ a) Finset.univ) w).trans (Finset.sum_apply _ _ _)
  have s : Function.Surjective (Matrix.of fun a j => δ a (z j)).vecMulLinear := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun v o =>
    funext fun b => by simpa [e, hδ] using h (∑ a, v a • δ a) (fun j => (e v _).trans (congrFun o j)) (τ b))
  choose v w573381 using fun i => s (Pi.single i 1)
  exact ⟨fun i => ∑ a, v i a • δ a, fun i j => (e _ _).trans ((congrFun (w573381 i) j).trans (Pi.single_apply _ _ _))⟩
def w196953 (p : ℕ) (A : Subalgebra k E) (e σ : E) : Prop := ∃ (D : Fin p → Derivation k E E) (z : Fin p → E), (∀ b, (∀ a ∈ A, D b a ∈ A) ∧ D b e / e ∈ A) ∧ (∀ i, z i ≠ 0) ∧
  (Matrix.of fun b i => D b (z i) / z i).det = σ ^ p
theorem v807956 [Finite ι] {γ : ι → E} (hA : A = Algebra.adjoin k (range γ)) (fr : ∀ D : Derivation k E E, (∀ l, D (γ l) = 0) → ∀ w, D w = 0) {τ z : Fin p → E}
    {δ : Fin p → Derivation k E E} (hδ : ∀ a b, δ a (τ b) = if a = b then 1 else 0) (q : PrimeSpectrum A) {n : Fin p → ℕ} {e : E} (e0 : e ≠ 0)
    (hz : ∀ i, z i ∈ w797567 q ∧ z i ≠ 0) (sp : ∀ w ∈ w797567 q, ∃ c : Fin p → E, (∀ i, c i ∈ w797567 q) ∧ KaehlerDifferential.D k E w = ∑ i, c i • KaehlerDifferential.D k E (z i))
    (u₁ : (∏ i, z i ^ n i) / e ∈ w797567 q) (w188269 : e / ∏ i, z i ^ n i ∈ w797567 q) : ∃ σ : A, σ ∉ q.asIdeal ∧ w196953 p A e σ := by
  have w609610 : ∀ w ∈ w797567 q, ∃ c : Fin p → E, (∀ i, c i ∈ w797567 q) ∧ ∀ D : Derivation k E E, D w = ∑ i, c i * D (z i) := fun w m => (sp w m).imp fun c h => ⟨h.1, fun D => by
    simpa only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] using congrArg D.liftKaehlerDifferential h.2⟩
  have w656176 : ∀ l, γ l ∈ w797567 q := fun l => ⟨1, q.2.one_notMem, mul_mem (one_mem A) (hA.ge (Algebra.subset_adjoin ⟨l, rfl⟩))⟩
  obtain ⟨d, hd⟩ := v757872 (z := z) hδ fun D o => fr D fun l => let ⟨c, _, h⟩ := w609610 _ (w656176 l); by simp [h, o]
  have w374330 : ∀ i, ∀ w ∈ w797567 q, z i * d i w ∈ w797567 q := fun i w m => by
    obtain ⟨c, a, h⟩ := w609610 w m
    simpa [h, hd] using mul_mem (hz i).1 (a i)
  have w833574 : ∀ i j, z i * d i (z j) / z j = if i = j then 1 else 0 := fun i j => by
    rcases eq_or_ne i j with rfl | o
    · simp [hd, (hz i).2]
    · simp [hd, o, o.symm]
  have w553964 : ∀ i, z i * d i e / e ∈ w797567 q := fun i => by
    let Q : Submonoid E :=
      { carrier := {w | w ≠ 0 ∧ z i * d i w / w ∈ w797567 q}
        one_mem' := ⟨one_ne_zero, by simp⟩
        mul_mem' := fun {x y} a b => ⟨mul_ne_zero a.1 b.1, mem_of_eq_of_mem (by
          rw [(d i).leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ a.1 b.1]
          ring) (show _ ∈ (w797567 q : Set E) from add_mem a.2 b.2)⟩ }
    have m : ∏ j, z j ^ n j ∈ Q := prod_mem fun j _ => pow_mem (show z j ∈ Q from ⟨(hz j).2, by
      rw [w833574]
      split_ifs
      exacts [one_mem _, zero_mem _]⟩) _
    have t := mul_mem (show e / ∏ j, z j ^ n j ∈ Q from ⟨div_ne_zero e0 m.1, by
      rw [div_eq_mul_inv _ (e / _), inv_div]
      exact mul_mem (w374330 i _ w188269) u₁⟩) m
    rw [div_mul_cancel₀ _ m.1] at t
    exact t.2
  obtain ⟨σ, s0, s⟩ := den q (y := fun l : Fin p × Option ι => l.2.elim (z l.1 * d l.1 e / e) fun j => z l.1 * d l.1 (γ j)) fun l => by
    rcases l with ⟨i, _ | j⟩
    exacts [w553964 i, w374330 i _ (w656176 j)]
  refine ⟨σ, s0, fun i => (σ : E) • z i • d i, z, fun i => ⟨fun a m => ?_, mem_of_eq_of_mem (mul_div_assoc _ _ _) (show _ ∈ (A : Set E) from s (i, none))⟩, fun i => (hz i).2, ?_⟩
  · show ((σ : E) • z i • d i) a ∈ A
    generalize hD : (σ : E) • z i • d i = D
    have g : ∀ l, D (γ l) ∈ A := fun l => hD ▸ s (i, some l)
    induction hA.le m using Algebra.adjoin_induction with
    | mem _ t => exact t.choose_spec ▸ g _
    | algebraMap c => exact (D.map_algebraMap c).symm ▸ zero_mem A
    | add x y u v a b => exact (map_add D x y).symm ▸ add_mem (a (hA.ge u)) (b (hA.ge v))
    | mul x y u v a b => exact (D.leibniz x y).symm ▸ add_mem (mul_mem (hA.ge u) (b (hA.ge v))) (mul_mem (hA.ge v) (a (hA.ge u)))
  · rw [← Fin.prod_const, ← Matrix.det_diagonal]
    refine congrArg _ (Matrix.ext fun i j => (mul_div_assoc _ _ _).trans ?_)
    show _ * (z i * d i (z j) / z j) = _
    rw [w833574, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
theorem w312980 {P : A → Prop} (h : ∀ q : PrimeSpectrum A, q.asIdeal.IsMaximal → ∃ σ ∉ q.asIdeal, P σ) : ∃ T : Finset A, (∀ σ ∈ T, (σ : E) ≠ 0 ∧ P σ) ∧
    ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → ∃ σ ∈ T, O.valuation σ = 1 := by
  obtain ⟨T, a, b⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one (.span {σ : A | (σ : E) ≠ 0 ∧ P σ})).1 (by_contra fun n => by
    obtain ⟨m, u, v⟩ := Ideal.exists_le_maximal _ n
    obtain ⟨σ, s, t⟩ := h ⟨m, u.isPrime⟩ u
    exact s (v (Ideal.subset_span ⟨fun z => s ((Subtype.ext z : σ = 0) ▸ zero_mem _), t⟩))))
  refine ⟨T, a, fun O o => by_contra fun n => ?_⟩
  have le : ∀ x : A, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (o x x.2)
  refine (map_one O.valuation).not_lt (Submodule.span_induction (p := fun (x : A) _ => O.valuation x < 1) (fun x m => (le x).lt_of_ne fun e => n ⟨x, m, e⟩)
    ((map_zero _).trans_lt one_pos) (fun x y _ _ => O.valuation.map_add_lt) (fun c x _ l => (map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (le c)).trans_lt l)) b)
theorem v642218 [Finite ι] [Nonempty ι] {x : ι → E} (h : ∀ i, x i ≠ 0) (O : ValuationSubring E) (o : ∀ c, algebraMap k E c ∈ O) :
    ∃ b, ∀ a ∈ Algebra.adjoin k (range fun i => x i / x b), a ∈ O := by
  obtain ⟨b, m⟩ := Finite.exists_max fun i => O.valuation (x i)
  refine ⟨b, fun a t => ?_⟩
  induction t using Algebra.adjoin_induction with
  | mem _ t =>
    obtain ⟨i, rfl⟩ := t
    exact (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le ((div_le_one₀ (O.valuation.pos_iff.2 (h b))).2 (m i)))
  | algebraMap c => exact o c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
theorem first (f : (⊤ : IntermediateField k E).FG) {T : Set E} (t : T.Finite) : ∃ (M : ℕ) (x : Fin (M + 1) → E), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧
    IntermediateField.adjoin k (range x) = ⊤ ∧ ∀ a ∈ T, a ≠ 0 → a ∈ range x := by
  obtain ⟨S, s⟩ := f
  obtain ⟨M, y, -, e⟩ := ((S.finite_toSet.union t).diff (t := {0})).fin_param
  have m : ∀ a ∈ ↑S ∪ T, a ≠ 0 → a ∈ range (Fin.cons 1 y : Fin (M + 1) → E) := fun a u v => let ⟨i, w⟩ := e.ge ⟨u, v⟩; ⟨i.succ, w⟩
  exact ⟨M, Fin.cons 1 y, rfl, Fin.cases one_ne_zero fun i => (e.le ⟨i, rfl⟩).2, eq_top_iff.2 (s.ge.trans (IntermediateField.adjoin_le_iff.2 fun a u =>
    (eq_or_ne a 0).elim (fun z => z ▸ zero_mem _) fun z => IntermediateField.subset_adjoin _ _ (m a (.inl u) z))), fun a u => m a (.inr u)⟩
end w341306.w803503
