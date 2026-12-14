import P.M62711
import P.M61471
set_option autoImplicit false

open Matrix
open Fintype (card)
namespace w249175.P.v974137
variable {ι κ D : Type} [Fintype ι] [Fintype κ] [AddCommGroup D] {k : w036667} {R : ℕ} {ξ : D → ι → Q}

theorem v121055 (hk : w678707) {x : ι → Q} {y : κ → Q} (h : ∀ j, ∃ i, y j = x i ∨ y j = -x i) : ht y ≤ ht x :=
  (hk ι κ x y).2.2.2.2.2.1 fun j => .inr ((h j).imp fun _ e => e.elim (fun e => ⟨1, IsOfFinOrder.one, by rw [e, one_mul]⟩)
    fun e => ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [e, neg_one_mul]⟩)

theorem w581994 (hk : w678707) (G : Matrix κ ι Q) {B : ℝ} (h : ∀ i, ht (v122109 (G i)) ≤ B) : ht (v122109 fun p : κ × ι => G p.1 p.2) ≤ card κ * B := by
  classical
  have : ∀ s : Finset κ, ht (v122109 fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1) ≤ s.card * B := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (v121055 hk (x := v454453 0 (1 : Unit → Q)) fun j => ⟨Fin.elim0, .inl (by cases j <;> simp [v122109, v454453])⟩).trans_eq ((hk Unit Unit 1 1).2.2.2.2.1 0 |>.trans (by simp))
    | insert a s n ih =>
      refine (v121055 hk (x := v122109 (Sum.elim (G a) fun p : κ × ι => if p.1 ∈ s then G p.1 p.2 else 1)) ?_).trans ((hk _ _ _ _).2.2.2.2.2.2.1.trans ?_)
      · rintro (_ | ⟨i, j⟩)
        · exact ⟨none, .inl rfl⟩
        by_cases e : i = a
        · exact ⟨some (.inl j), .inl (by simp [v122109, e])⟩
        · exact ⟨some (.inr (i, j)), .inl (by simp [v122109, e])⟩
      · rw [Finset.card_insert_of_notMem n]
        push_cast
        linarith [h a]
  simpa using this Finset.univ

omit [Fintype ι] in
theorem w430255 (e : ℕ) (c : Q) (x : ι → Q) : v454453 e (c • x) = c ^ e • v454453 e x := funext fun w => by simp [v454453, Finset.prod_mul_distrib]

theorem w670872 (t : v261831 k R ξ) (s : Q ≃ₐ[k] Q) (a b : D) : ∃ a' b', (∀ i, s (ξ a i) = ξ a' i) ∧ (∀ i, s (ξ b i) = ξ b' i) ∧ (∀ i, s (ξ (a + b) i) = ξ (a' + b') i) ∧
    (∀ i, s (ξ (a - b) i) = ξ (a' - b') i) ∧ ∀ i, s (ξ 0 i) = ξ 0 i := by
  obtain ⟨U, h⟩ := t.w670872 s a b
  exact ⟨U a, U b, fun i => by simpa using congrFun (h 1 0) i, fun i => by simpa using congrFun (h 0 1) i, fun i => by simpa using congrFun (h 1 1) i,
    fun i => by simpa [sub_eq_add_neg] using congrFun (h 1 (-1)) i, fun i => by simpa using congrFun (h 0 0) i⟩

theorem v665726 (t : v261831 k R ξ) : w231743 k (ξ 0) := fun i => by
  obtain ⟨c, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (ξ 0 i)).2 fun s => (w670872 t s 0 0).elim fun _ h => h.elim fun _ h => h.2.2.2.2 i
  exact e ▸ c.2

theorem w997294 (hk : w678707) (lin : w013658) (t : v261831 k R ξ) {o : ι} (z : ξ 0 o ≠ 0) : ∃ L : w403676 ι, (∀ i, w231743 k (L i)) ∧ v307400 ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧
    ∀ H, w632181 ξ H → ∀ i, ht (v122109 (L i)) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := by
  obtain ⟨L₀, e₀⟩ := t.exact
  have : ∀ i : ι × ι, ∃ l : (Fin 2 → ι) × (Fin 2 → ι) → Q, w231743 k l ∧ (∀ a b, l ⬝ᵥ w401430 (v454453 2 (ξ a)) (v454453 2 (ξ b)) = ξ 0 o * ξ 0 o * w401430 (ξ (a + b)) (ξ (a - b)) i) ∧
      ∀ H, w632181 ξ H → ht (v122109 l) ≤ (card ι ^ 4 + 1 : ℕ) * (4 * H + (card ι ^ 4 + 1 : ℕ)) := fun i => by
    obtain ⟨G, g1, g2, w731638⟩ := lin (D × D) (Option _) k (fun p w => w.elim (-(ξ 0 o * ξ 0 o * w401430 (ξ (p.1 + p.2)) (ξ (p.1 - p.2)) i)) (w401430 (v454453 2 (ξ p.1)) (v454453 2 (ξ p.2)))) fun s p => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := w670872 t s p.1 p.2
      exact ⟨(a, b), 1, one_ne_zero, funext fun w => by cases w <;> simp [w401430, v454453, h1, h2, h3, h4, h5]⟩
    obtain ⟨j, n⟩ : ∃ j, G j none ≠ 0 := by
      by_contra! n
      obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 (v122109 ((ξ 0 o * ξ 0 o) • L₀ i))).1 fun p => by
        rw [dotProduct, Fintype.sum_option, ← e₀]
        exact (congrArg₂ (· + ·) (one_mul _) (smul_dotProduct _ _ _)).trans (neg_add_cancel _))
      simpa [n, v122109] using congrFun e none
    refine ⟨(G j none)⁻¹ • G j ∘ some, fun w => mul_mem (inv_mem (g1 j none)) (g1 j (some w)), fun a b => ?_, fun H h => ?_⟩
    · have := (g2 _).2 (Submodule.subset_span ⟨j, rfl⟩) (a, b)
      rw [dotProduct, Fintype.sum_option] at this
      rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ n]
      exact (eq_neg_of_add_eq_zero_right this).trans ((neg_mul_eq_mul_neg _ _).trans (congrArg _ (neg_neg _)))
    · rw [← (hk _ Unit (G j) 1).2.1 _ ⟨_, n, funext fun w => by cases w <;> simp [v122109, n]⟩]
      refine (v121055 hk (x := v122109 (G j)) fun w => ⟨some w, .inl rfl⟩).trans ((w731638 (4 * H) (mul_nonneg (by norm_num) ((hk _ Unit _ 1).1.trans (h 0 Fin.elim0))) (fun p => ?_) j).trans_eq ?_)
      · refine (v121055 hk (x := v454453 4 fun q : Fin 5 × ι => ξ (![p.1, p.2, p.1 + p.2, p.1 - p.2, 0] q.1) q.2) ?_).trans
          (((hk _ Unit _ 1).2.2.2.2.1 4).trans_le (mul_le_mul_of_nonneg_left (h 5 _) (Nat.cast_nonneg 4)))
        rintro (_ | ⟨u, w⟩)
        · exact ⟨![(4, o), (4, o), (2, i.1), (3, i.2)], .inr (by simp [w401430, v454453, Fin.prod_univ_four, mul_assoc])⟩
        · exact ⟨![(0, u 0), (0, u 1), (1, w 0), (1, w 1)], .inl (by simp [w401430, v454453, Fin.prod_univ_four, mul_assoc])⟩
      · rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  choose L l1 w079641 w166225 using this
  exact ⟨L, l1, fun a b => funext fun i => by
    show ((ξ 0 o * ξ 0 o)⁻¹ • L i) ⬝ᵥ w401430 (v454453 2 (ξ a)) (v454453 2 (ξ b)) = _
    rw [smul_dotProduct, w079641, smul_eq_mul, inv_mul_cancel_left₀ (mul_ne_zero z z)], fun H h i => w166225 i H h⟩

theorem v537254 (w420966 : w573538) (hk : w678707) (lin : w013658) {T : Type} [AddCommGroup T] {β : ℕ} {x : T → ι → Q} {τ : D →+ T} (m : w794653 k R β x ξ τ) {o : ι} (z : ξ 0 o ≠ 0) :
    ∃ (L : w403676 ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q), (∀ i, w231743 k (L i)) ∧ (∀ i, w231743 k (G i)) ∧ v307400 ξ ((ξ 0 o * ξ 0 o)⁻¹ • L) ∧ (∀ y ≠ 0, G *ᵥ v454453 β y = 0 ↔ ∃ a, w478944 y (x a)) ∧
      w878349 k (x 0) ∧ ∀ H, w632181 ξ H → ht (co L G) ≤ w731930 1 R * (H + 1) := by
  obtain ⟨L, l1, w079641, w166225⟩ := w997294 hk lin m.tor z
  obtain ⟨G, g1, g2, w731638⟩ := lin D _ k (fun a => v454453 β (ξ a)) fun s a => by
    obtain ⟨a', -, h, -⟩ := w670872 m.tor s a a
    exact ⟨a', 1, one_ne_zero, funext fun w => by simp [v454453, h]⟩
  have e : ∀ {p y y'}, w478944 y y' → (p ⬝ᵥ v454453 β y = 0 ↔ p ⬝ᵥ v454453 β (y' : ι → Q) = 0) := by
    rintro p _ y ⟨c, c0, rfl⟩
    rw [w430255, dotProduct_smul, smul_eq_zero_iff_right (pow_ne_zero _ c0)]
  refine ⟨L, G, l1, g1, w079641, fun y w253539 => ⟨fun h => m.cut y w253539 fun p k => ?_, fun ⟨a, h⟩ => funext fun i => (e h).2 (m.dense a β (G i) (Set.forall_mem_range.2 fun b =>
    (e (m.par b)).1 ((g2 _).2 (Submodule.subset_span ⟨i, rfl⟩) b)))⟩, ⟨_, v665726 m.tor, ?_⟩, fun H h => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((g2 p).1 fun a => (e (m.par a)).2 (k _))
    rw [sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ (congrFun h i))
  · obtain ⟨c, c0, u⟩ := m.par 0
    exact ⟨c⁻¹, inv_ne_zero c0, by rw [u, inv_smul_smul₀ c0, map_zero]⟩
  have H0 : 0 ≤ H := (hk _ Unit _ 1).1.trans (h 0 Fin.elim0)
  have h1 := w581994 hk L (w166225 H h)
  have h2 := w581994 hk G (w731638 (β * H) (by positivity) fun a => ((hk _ Unit _ 1).2.2.2.2.1 β).trans_le
    (mul_le_mul_of_nonneg_left ((v121055 hk fun i => ⟨(0, i), .inl rfl⟩).trans (h 1 fun _ => a)) β.cast_nonneg))
  have h3 := (Nat.cast_le (α := ℝ)).2 ((v952775 (N := card ι) (β := β) (Nat.le_add_left _ R) (by have := m.le.1; omega)).trans (w420966.2.2.1 0 R _ (w420966.2.1 0 R)))
  rw [Fintype.card_prod] at h1
  rw [Fintype.card_fun, Fintype.card_fin] at h2
  exact (hk _ _ _ _).2.2.2.2.2.2.1.trans ((add_le_add h1 h2).trans ((v974137.v957874 H0).trans (mul_le_mul_of_nonneg_right h3 (by positivity))))

end w249175.P.v974137
open w249175 w249175.P.v974137

theorem w249175.P.v144078 (w420966 : w249175.w573538) (hk : w249175.w678707) (lin : w249175.w013658) : w249175.v824674 := by
  intro ι T D _ _ _ k R β x ξ τ m
  obtain ⟨L₀, e₀⟩ := m.tor.exact
  obtain ⟨o, z⟩ : ∃ o, ξ 0 o ≠ 0 := Function.ne_iff.1 (by
    obtain ⟨c, c0, u⟩ := m.par 0
    rw [u]
    exact smul_ne_zero c0 ((m.ext L₀ e₀).ne _))
  obtain ⟨L, G, l1, g1, w079641, c, w628036, h⟩ := v537254 w420966 hk lin m z
  refine ⟨L, G, ⟨l1, g1, ⟨_, inv_mem (mul_mem (v665726 m.tor o) (v665726 m.tor o)), w079641⟩, ⟨(m.ext _ w079641).ne, fun a b => ?_⟩, c⟩, w628036, h⟩
  obtain ⟨c, c0, u⟩ := (m.ext _ w079641).add a b
  rw [v008408, smul_mulVec, inv_smul_eq_iff₀ (mul_ne_zero z z), smul_smul] at u
  exact ⟨_, mul_ne_zero (mul_ne_zero z z) c0, u⟩
