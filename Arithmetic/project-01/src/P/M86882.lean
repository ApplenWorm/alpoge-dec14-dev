import P.M32477
import P.M64263
import P.M87784
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height IntermediateField
namespace w675311.D

namespace w260135
variable {E K F ι : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F]

theorem clear {x : ι → E} (t : adjoin ℚ (Set.range x) = ⊤) (T : Finset E) : ∃ (u : MvPolynomial ι ℚ) (n : E → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ ∀ g ∈ T, aeval x u * g = aeval x (n g) := by
  classical
  choose p q n e using w593353.w972899 t
  refine ⟨∏ w ∈ T, q w, fun w => (∏ w ∈ T.erase w, q w) * p w, by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => n w, fun w hw => ?_⟩
  rw [← Finset.prod_erase_mul T q hw, map_mul, map_mul, mul_assoc, e]

theorem lift {x : ι → E} {y : ι → K} {u : MvPolynomial ι ℚ} (s : w565168 x y) (n : aeval y u ≠ 0) {B : Subalgebra ℚ K} {ev : K → F}
    (h : w472580 B ev) (d : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0) : ∃ (A : Subalgebra ℚ E) (e : E → F), w472580 A e ∧
      (∀ (g : E) (P : MvPolynomial ι ℚ) (v : K), aeval x u * g = aeval x P → aeval y P = aeval y u * v → v ∈ B → g ∈ A ∧ e g = ev v) ∧
      ∀ (g : E) (P P' : MvPolynomial ι ℚ), aeval x u * g = aeval x P → aeval x u * g⁻¹ = aeval x P' → g ∈ A ∨ g⁻¹ ∈ A ∧ e g⁻¹ = 0 := by
  have k : ∃ φ : w593353.v807956 x u →+* K, ∀ a : w593353.v807956 x u, w593353.ev x y a = φ a := ⟨w593353.hom s n, fun _ => rfl⟩
  obtain ⟨A, m, i⟩ := comp h k
  have l : ∀ (g : E) (P : MvPolynomial ι ℚ), aeval x u * g = aeval x P → g ∈ w593353.v807956 x u := fun g P e => ⟨P, 1, by rwa [pow_one]⟩
  refine ⟨A, _, i, fun g P v e f b => ?_, fun g P P' e e' => ?_⟩
  · have o : w593353.ev x y g = v := w593353.w362701 s ⟨P, u, n, e, f.symm⟩
    exact ⟨(m g).2 ⟨l g P e, by rwa [o]⟩, congrArg ev o⟩
  · have o := w050488 k (l g P e) (l _ P' e')
    exact (d (w593353.ev x y g)).imp (fun b => (m g).2 ⟨l g P e, b⟩) fun b =>
      ⟨(m _).2 ⟨l _ P' e', by rw [o]; exact b.1⟩, (congrArg ev o).trans b.2⟩

end w260135

open w260135 in
theorem w513452 : w591775 → w439786 → w034347 → w360574 := by
  intro _ w168457 no E ι _ _ _ s p x ψ τ t w353116 K _ _ T fg
  classical
  obtain ⟨r, q, b, tb, no⟩ := no K fg
  obtain ⟨T₀, T₁, c, l₀, w353116⟩ := w353116 r
  obtain ⟨T', c', s', τ', l', w090228, h'⟩ := w168457 E p τ T₀ l₀
  obtain ⟨U, d, sU, -, -, d0, hU⟩ := w168457 K q b T fun z _ => tb.isAlgebraic_field.isAlgebraic z
  obtain ⟨u, n, u0, hn⟩ := clear t (T' ∪ (T₁ ∪ T₁.image (·⁻¹)))
  obtain ⟨z, w954871, w622489, w846178⟩ : ∃ z : Fin p ⊕ Fin T'.card → E, (∀ a, z (.inl a) = τ a) ∧ (∀ i, z i ∈ T') ∧ ∀ g ∈ T', ∃ i, z i = g :=
    ⟨Sum.elim τ fun i => T'.equivFin.symm i, fun _ => rfl, Sum.rec τ' fun i => (T'.equivFin.symm i).2,
      fun g m => ⟨.inr (T'.equivFin ⟨g, m⟩), congrArg Subtype.val (T'.equivFin.symm_apply_apply ⟨g, m⟩)⟩⟩
  have w488112 : ∀ i, aeval x u * z i = aeval x (n (z i)) := fun i => hn _ (Finset.mem_union_left _ (w622489 i))
  refine ⟨T'.card, u, fun i => n (z i), u0, fun a => by rw [← w488112, w954871], fun i => by
    rw [← w488112, mul_div_cancel_left₀ _ u0]; exact l' _ (w622489 i), ?_⟩
  refine Set.Finite.of_injOn (f := fun v => Sum.elim v (Subtype.val : U → K)) ?_
    (fun v _ v' _ e => funext fun i => congrFun e (.inl i)) (no ((Fin p ⊕ Fin T'.card) ⊕ U)
      (max (c' * (r + p * (|c| * (1 + T.card * (d * (r + 1)))))) (d * (r + 1))))
  intro v w573381 F _ _ B ev fr w136914 dec w490702 w843171
  have w685942 : ∀ g, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0 := fun g => dec {g} g (Finset.mem_singleton_self g)
  have w109557 := w739387 (F := F)
  have S0 : 0 ≤ ∑ j, logHeight₁ (ev (b j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have P0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j)) := by linarith
  have w575353 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have fr' : (Module.finrank ℚ F : ℝ) ≤ r := Nat.cast_le.2 fr
  have w803620 : (U : Set K) ⊆ B := fun g m => w843171 (.inr ⟨g, m⟩)
  have hU' := fun g (m : g ∈ U) => (hU F B ev w803620 w136914 g m).trans (w232604 d0 w575353 fr' w109557 S0)
  obtain ⟨M, M0, w234606, hM⟩ := den T ev
  have w872806 : Real.log M ≤ T.card * (d * (r + 1)) * (1 + Real.log |(discr F : ℝ)| + ∑ j, logHeight₁ (ev (b j))) := by
    refine w234606.trans ((Finset.sum_le_card_nsmul _ _ _ fun g m => hU' g (sU m)).trans_eq ?_)
    rw [nsmul_eq_mul, ← mul_assoc]
  have L : ∀ y : ι → K, w565168 x y → aeval y u ≠ 0 → (∀ i, aeval y (n (z i)) = aeval y u * v i) → ∃ (A : Subalgebra ℚ E) (e : E → F),
      w472580 A e ∧ w070497 A e T₁ ∧ (∀ i, z i ∈ A ∧ e (z i) = ev (v i)) ∧ ∀ i, y i ∈ B → x i ∈ A ∧ e (x i) = ev (y i) := fun y w419095 ny w445233 => by
    obtain ⟨A, e, i, f, g⟩ := lift w419095 ny w136914 w685942
    exact ⟨A, e, i, fun a m => g a _ _ (hn _ (Finset.mem_union_right _ (Finset.mem_union_left _ m)))
      (hn _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)))),
      fun j => f _ _ _ (w488112 j) (w445233 j) (w843171 (.inl j)), fun j m => f _ (u * X j) _ (by rw [map_mul, aeval_X]) (by rw [map_mul, aeval_X]) m⟩
  obtain ⟨y₀, s₀, n₀, -, e₀⟩ := w573381 ⊤ fun _ _ => ValuationSubring.mem_top _
  obtain ⟨A₀, w123069, i₀, -, z₀, -⟩ := L y₀ s₀ n₀ e₀
  have w878625 : (T' : Set E) ⊆ A₀ := fun g m => by
    obtain ⟨i, rfl⟩ := w846178 g m
    exact (z₀ i).1
  have hτ := w353116 F M A₀ w123069 fr M0 (fun g m => w878625 (s' m)) i₀ fun w e => by
    obtain ⟨O, w958869, w370381⟩ := ring w136914 w685942 w
    obtain ⟨y, w419095, ny, ⟨gy, l, w733344⟩, w445233⟩ := w573381 O fun g m => (w958869 g).2 ⟨w803620 (sU m), hM w e g m⟩
    obtain ⟨A, e, iA, dA, w470140, xA⟩ := L y w419095 ny w445233
    have w201393 := fun i => (w958869 _).1 (gy i)
    refine ⟨A, e, iA, dA, fun g m => ?_, fun i => ⟨(xA i (w201393 i).1).1, by rw [(xA i (w201393 i).1).2]; exact (w201393 i).2⟩, l, ?_⟩
    · obtain ⟨i, rfl⟩ := w846178 g (s' m)
      exact ⟨(w470140 i).1, (w470140 i).2.trans (z₀ i).2.symm⟩
    · have o : e ∘ x = ev ∘ y := funext fun i => (xA i (w201393 i).1).2
      rw [o, ← (w601054 w136914 (fun i => (w201393 i).1) _).2]
      exact w370381 _ w733344
  rintro (i | g)
  · refine ((congrArg logHeight₁ (z₀ i).2).ge.trans (h' F A₀ w123069 w878625 i₀ _ (w622489 i))).trans
      ((w667671 w090228 w575353 fr' w109557 S0 ?_).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) P0))
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => (hτ a).trans (w006725 (Real.log_natCast_nonneg M) w109557 S0 w872806)).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
  · exact (hU' g g.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) P0)

end w675311.D
