import P.M73504
import P.M25832
import P.M32523

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w837530.w802580
open Matrix w581521 w581521.L w175273 w175273.v071449 Set Filter MvPolynomial
open w228282 (v708981)
open w299695 (w042895)
theorem w171100 {ι κ : Type} [Finite κ] (P : ι → MvPolynomial κ ℂ) :
    ∃ T : Finset ι, ∀ x i, eval x (P i) ≠ 0 → ∃ j ∈ T, eval x (P j) ≠ 0 := by
  classical
  obtain ⟨T, t, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (Ideal.span (range P)))
  obtain ⟨T, -, rfl⟩ := Finset.subset_set_image_iff.1 (t.trans_eq image_univ.symm)
  exact ⟨T, fun x i n => by_contra fun u => n ((e.le.trans (Ideal.span_le (I := RingHom.ker (eval x)).2 fun f w =>
    let ⟨j, a, b⟩ := Finset.mem_image.1 w; b ▸ not_not.1 fun z => u ⟨j, a, z⟩)) (Ideal.subset_span ⟨i, rfl⟩))⟩
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {Γ : Subgroup (w473129 n)} {k c : ℕ} {F : w196953 D μ₀ → ℂ}
  {H : ℕ → w295602 n ℚ → Prop}
variable (D μ₀ Γ H) in
def w326116 (k c : ℕ) : Submodule ℂ (w196953 D μ₀ → ℂ) := .span ℂ {F | ∃ χ, H c χ ∧ w232148 D μ₀ Γ k χ F}
variable (D μ₀ Γ H) in
def w279730 (δ : ℕ) : Set (w295602 n ℂ → ℂ) := {F | ∃ k ≤ δ, ∃ (s : Finset (w295602 n ℚ)) (f : w295602 n ℚ → w196953 D μ₀ → ℂ),
  (∀ χ ∈ s, H δ χ ∧ w232148 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
theorem w307448 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) {χ} (h : F ∈ v141761 D μ₀ Γ k χ) : ∀ᶠ c in atTop, F ∈ w326116 D μ₀ Γ H k c := by
  induction h using Submodule.span_induction with
  | mem F h => exact h.elim fun χ u => (ht χ).mono fun _ v => Submodule.subset_span ⟨χ, v, u.1⟩
  | zero => exact .of_forall fun _ => zero_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ u => add_mem u.1 u.2
  | smul z _ _ h => exact h.mono fun _ => Submodule.smul_mem _ z
theorem w924875 (x : w632472 D μ₀) (h : F ∈ w326116 D μ₀ Γ H k c) (l : k ≤ c) :
    ∃ Φ ∈ w279730 D.v906890 μ₀ Γ H c, ∀ μ B, w012146 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (w295602 n ℚ)) (f : w295602 n ℚ → w196953 D μ₀ → ℂ), (∀ χ ∈ s, H c χ ∧ w232148 D μ₀ Γ k χ (f χ)) ∧
      F = ∑ χ ∈ s, f χ := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ u => ⟨{χ}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨(p χ u).1, by simpa using w775171 (p χ u).2 (p χ u).2 z 0⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      exacts [⟨(p χ v).1, by simpa using w775171 (p χ v).2 (p' χ v').2 1 1⟩, p χ v, p' χ v', ((Finset.mem_union.1 u).elim v v').elim]
  have q : ∀ μ B, w012146 D μ₀ μ B → ((if ∀ B, w012146 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := x.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).2.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, l, s, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1, (p χ o).2.2, (p χ o).2.3, (p χ o).2.4, (p χ o).2.5⟩, fun _ _ y v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
variable {κ : Type} [Fintype κ] {G : κ → w196953 D μ₀ → ℂ}
theorem w355366 (h : ∀ i, ∃ χ, G i ∈ v141761 D μ₀ Γ k χ) (i₀) (α : Multiset κ) : ∃ χ, G i₀ * (α.map G).prod ∈ v141761 D μ₀ Γ (k * (α.card + 1)) χ := by
  induction α using Multiset.induction with
  | empty => simpa using h i₀
  | cons i α ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm, mul_comm (G i), Multiset.card_cons, mul_add_one]
    exact ih.elim fun _ u => (h i).elim fun _ v => ⟨_, w332664 u v⟩
theorem w033451 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (h : ∀ i, ∃ χ, G i ∈ v141761 D μ₀ Γ k χ) (i₀) (d : ℕ) : ∀ᶠ c in atTop, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous d →
    (fun B => G i₀ B * eval (G · B) P) ∈ w326116 D μ₀ Γ H (k * (d + 1)) c := by
  classical
  refine ((eventually_all_finite (Finsupp.finite_of_degree_eq d)).2 fun α _ => (w355366 h i₀ α.toMultiset).elim fun _ => w307448 ht).mono
    fun c u P p => ?_
  have d' : ∀ α ∈ P.support, α.degree = d := fun α v => by_contra fun z => mem_support_iff.1 v (p.coeff_eq_zero z)
  convert sum_mem fun α v => Submodule.smul_mem _ (P.coeff α) (show _ ∈ w326116 D μ₀ Γ H (k * (d + 1)) c by
    have := u α (d' α v); rwa [Finsupp.card_toMultiset, show α.sum (fun _ => id) = d from d' α v] at this) using 1
  ext B
  simp [eval_eq, Finset.mul_sum, Finset.prod_multiset_map_count, mul_left_comm]
variable {B₀ : w196953 D μ₀} {k₀ χ₀ E} (K : v870906 B₀ k₀ χ₀ E) (A : v724242 D μ₀ Γ) {Θ : w295602 n ℂ → κ → ℂ}
  (w457948 : ∀ i, ∃ χ f, w951978 D μ₀ 0 χ f ∧ ∀ μ B, w012146 D μ₀ μ B → f B = Θ μ i) (ne : ∀ μ ∈ v202846 D μ₀, Θ μ ≠ 0)
  (pa : ∀ γ ∈ Γ, ∀ μ ∈ v202846 D μ₀, w810138.w478944 (Θ μ) (Θ (w656176 ℂ γ *ᵥ μ)))
include K A w457948 ne pa
theorem v343061 {μ B} (y : w012146 D μ₀ μ B) : ∃ (k : ℕ) (i₀ : κ) (G : κ → w196953 D μ₀ → ℂ), (∀ i, ∃ χ, G i ∈ v141761 D μ₀ Γ k χ) ∧ G i₀ B ≠ 0 ∧
    ∀ μ B, w012146 D μ₀ μ B → G i₀ B ≠ 0 → w810138.w478944 (Θ μ) (G · B) := by
  choose χ f p q using w457948
  obtain ⟨i₀, w583709⟩ := Function.ne_iff.1 (ne μ y.1)
  obtain ⟨c, S⟩ := K.w942729 A ((finite_range χ).insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := (eventually_all.2 fun i => K.w652773 (Γ := Γ) (𝒳 := insert χ₀ (range χ)) ⟨w326814 (p i), (p i).w609506 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) fun _ _ => rfl).exists
  have G := fun i => K.w269027 (c := c) (m := 2 * c + m) (mem_insert _ _) (g i) (by omega) 0
  simp only [zero_add, pow_one] at G
  choose Φ a1 a2 using fun j i => K.w488423 A (S _ K.fr) (K.w262274 (K.w596803 (K.w574907 (G i₀) j) (G i)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨j, n⟩ : ∃ j, Φ j i₀ B ≠ 0 := by_contra fun c => by
    have := w277985 (z' := fun i : Empty => i.elim) (by simpa only [pow_zero, one_mul] using (a2 0 i₀ B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j i₀ B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.w210189 (G i₀) K.fr).1.v401834 A ⟨μ, y⟩ 1
    rw [this, Subgroup.coe_one, w533388, w178345, w129485, Pi.mul_apply, q _ _ _ y] at i
    exact mul_ne_zero w583709 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  refine ⟨_, i₀, Φ j, fun i => ⟨_, a1 j i⟩, n, fun μ B y n => ?_⟩
  have e : ∀ i, Φ j i B * Θ μ i₀ = Φ j i₀ B * Θ μ i := fun i => ((a2 j i B ⟨μ, y⟩).mul_right _).unique (by
    convert (a2 j i₀ B ⟨μ, y⟩).mul_right _ using 2 with t
    obtain ⟨μ', v, rfl, -⟩ := w987057 A y t
    obtain ⟨s, -, w⟩ := pa _ t.out.2 _ v.1
    simp only [w, Pi.mul_apply, q _ _ _ v, Pi.smul_apply, smul_eq_mul]
    ring)
  have z : Θ μ i₀ ≠ 0 := fun z => ne μ y.1 (funext fun i => (mul_eq_zero.1 ((e i).symm.trans (mul_eq_zero_of_right _ z))).resolve_left n)
  exact ⟨_, div_ne_zero n z, funext fun i => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_right₀ _ z]⟩
theorem w215508 (ht : ∀ χ, ∀ᶠ c in atTop, H c χ) (w959335 : ∀ c, ∀ Φ ∈ w279730 D.v906890 μ₀ Γ H c, ∀ p ∈ v202846 D μ₀, Φ p ≠ 0 → ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧
    ∀ μ ∈ v202846 D μ₀, Φ μ = 0 → eval (Θ μ) P = 0) (δ : ℕ) : ∀ᶠ c in atTop, ∀ P, w042895 univ δ P → ∀ p ∈ v202846 D μ₀, eval (Θ p) P ≠ 0 →
      ∃ Φ ∈ w279730 D.v906890 μ₀ Γ H c, Φ p ≠ 0 ∧ ∀ μ ∈ v202846 D μ₀, eval (Θ μ) P = 0 → Φ μ = 0 := by
  choose! β y using K.ex
  choose k i₀ G g1 g2 w731638 using fun p : v202846 D μ₀ => v343061 K A w457948 ne pa (y p p.2)
  choose Q w087246 w105579 using fun p : v202846 D μ₀ => show ∃ P : MvPolynomial κ ℂ, eval (Θ p) P ≠ 0 ∧ ∀ μ ∈ v202846 D μ₀, G p (i₀ p) (β μ) = 0 →
      eval (Θ μ) P = 0 by
    obtain ⟨c, u, l⟩ := (((g1 p (i₀ p)).elim fun _ => w307448 ht).and (eventually_ge_atTop (k p))).exists
    obtain ⟨Φ, v, w⟩ := w924875 K.tow632472 u l
    exact (w959335 c Φ v p p.2 (mt (w _ _ (y p p.2)).1 (g2 p))).imp fun P t => ⟨t.1, fun μ m z => t.2 μ m ((w _ _ (y μ m)).2 z)⟩
  obtain ⟨T, t⟩ := w171100 Q
  refine (T.eventually_all.2 fun j _ => (eventually_all_finite (finite_le_nat δ)).2 fun d _ => (w033451 ht (g1 j) (i₀ j) d).and
    (eventually_ge_atTop (k j * (d + 1)))).mono fun c u P ⟨⟨d, l, h⟩, _⟩ p m z => ?_
  obtain ⟨j, w630743, w367541⟩ := t _ ⟨p, m⟩ (w087246 _)
  obtain ⟨Φ, v, w⟩ := w924875 K.tow632472 ((u j w630743 d l).1 P h) (u j w630743 d l).2
  have e : ∀ μ ∈ v202846 D μ₀, Φ μ = 0 ↔ G j (i₀ j) (β μ) ≠ 0 → eval (Θ μ) P = 0 := fun μ m => by
    rw [w _ _ (y μ m), mul_eq_zero, or_iff_not_imp_left]
    refine imp_congr_right fun z => ?_
    obtain ⟨s, s0, e⟩ := w731638 j _ _ (y μ m) z
    rw [e, w228282.w145791 h, mul_eq_zero_iff_left (pow_ne_zero _ s0)]
  exact ⟨Φ, v, fun w => z ((e p m).1 w (mt (w105579 j p m) w367541)), fun μ m z => (e μ m).2 fun _ => z⟩
end w837530.w802580
