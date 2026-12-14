import P.M86899
import P.M51192
import P.M99945
set_option autoImplicit false

noncomputable section
namespace w258468.w163673
open MvPolynomial IntermediateField Set
open w740347.w196953.J (w707046)

theorem w031609 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w420516 : w803620.w494866) (w840570 : w803620.w931621) (w499272 : w258468.w764964) : w258468.w435401 := by
  intro k K _ _ _ _ fg σ _ _ u D w357546 ac m m0 f w571971
  obtain ⟨O, w726233, w173738⟩ : ∃ O, w803620.w927134 k O ∧ ¬ w803620.w588642 D O m f 1 := by
    by_contra n
    exact w571971 fun O d => by_contra fun a => n ⟨O, d, a⟩
  obtain ⟨-, a2, a3⟩ := w840570 k K fg σ u D w357546 O w726233
  obtain ⟨w, i, w269440, un⟩ := (w824676 k K fg σ u D w357546 O w726233).resolve_left fun h => w173738 (by
    clear w173738 w571971
    induction m, m0 using Nat.le_induction with
    | base => exact h f
    | succ n _ ih => simpa only [mul_one] using (a3 _ _ _ ih).2.1 _ _ _ (h 1))
  rw [a2 w i m f 1 w269440 un, one_mul] at w173738
  obtain ⟨⟨D', w605472, -⟩, ch⟩ := w676138 k K fg σ w w269440.1
  have w630743 : w707046 D w * w707046 D' u = 1 := ((ch u D w357546).2 D' w605472 u).symm.trans (w803620.w719281.w760508 w357546.dual)
  have g1 : f * w707046 D' u ^ m ∉ O := fun o => w173738 (by
    have : f = f * w707046 D' u ^ m * w707046 D w ^ m := by rw [mul_assoc, ← mul_pow, mul_comm (w707046 D' u), w630743, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 o))
  generalize hg : f * w707046 D' u ^ m = g at g1
  have w586492 : g ≠ 0 := fun z => g1 (z ▸ zero_mem O)
  have g2 : (w i * g)⁻¹ ∈ O := by
    have := un.2.2 g⁻¹ (by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 g1)))
    rw [← O.valuation_le_one_iff, mul_inv, mul_comm, ← div_eq_mul_inv, map_div₀]
    exact div_le_one_of_le₀ this zero_le
  obtain ⟨θ, χ₀, top, w097175, e0, c0, d0⟩ := (w420516 k K fg σ O w i w269440).2 un
  let η : Option σ → K := fun o => o.elim θ w
  have w733864 : ∀ a : adjoin k (range w), algebraMap _ K a ∈ O → algebraMap _ K a ∈ w987681 k O (η ∘ some) := fun a => w565990 w269440.2.1 w269440.2.2 un.1 a a.2
  have mem : ∀ P : MvPolynomial (Option σ) k, aeval η P ∈ O := w688049 w726233.2 fun o => by
    cases o
    exacts [w414807 O w097175 e0 c0, w803620.w719281.w097851 w269440.2.1 w269440.2.2 _]
  obtain ⟨s, s1, s2, w624511⟩ := v807956 O θ χ₀ (w987681 k O η) w097175 e0 c0 d0 (fun a o => by
    obtain ⟨P, Q, v, e⟩ := w733864 a o
    exact ⟨rename some P, rename some Q, by rwa [aeval_rename], by rwa [aeval_rename, aeval_rename]⟩)
    ⟨X none, 1, by rw [map_one, map_one], by rw [map_one, one_mul, aeval_X]; rfl⟩ _ (top.ge mem_top) g2
  obtain ⟨A, B, w617146, eA⟩ := w194328 s1 s2 w624511
  obtain ⟨ψ, Q, w082472, e1, d1⟩ := w029846 η χ₀ fun n => w733864 _ (c0 n)
  have e2 : aeval η ψ = 0 := e1.trans (mul_eq_zero_of_right _ e0)
  have d2 : O.valuation (aeval η (pderiv none ψ)) = 1 := by
    rw [d1, map_mul, w082472, one_mul]
    exact d0
  obtain ⟨w674330, w399631⟩ := (w499272 k K σ).2 η w269440.1.1
  obtain ⟨χ, w013014, ir⟩ := w399631 fun z => by
    rw [(Submodule.eq_bot_iff _).1 z ψ (RingHom.mem_ker.2 e2), map_zero, map_zero, map_zero] at d2
    exact zero_ne_one d2
  obtain ⟨ρ, rfl⟩ := Ideal.mem_span_singleton.1 ((w674330 χ w013014 ir).le (RingHom.mem_ker.2 e2))
  have w739915 : aeval η χ = 0 := RingHom.mem_ker.1 w013014
  rw [pderiv_mul, map_add, map_mul _ χ, w739915, zero_mul, add_zero] at d2
  obtain ⟨q, w087246, w105579⟩ := w219048 mem (G := pderiv none χ * ρ * B) (by rw [map_mul, map_mul, d2, w617146, one_mul])
  rw [map_mul, map_mul] at w087246
  refine ⟨η, q, χ, A, B, i, D', ?_, w605472, ir, w739915, w105579 χ (by rw [w739915, map_zero]; exact zero_lt_one), left_ne_zero_of_mul (left_ne_zero_of_mul w087246), right_ne_zero_of_mul w087246,
    (eval_X _).symm.trans (w105579 (X (some i)) (by rw [aeval_X]; exact w269440.2.1)), ?_⟩
  · have : range η = range w ∪ {θ} := by
      rw [Option.range_eq, union_singleton]
      rfl
    rw [this, ← adjoin_adjoin_left, top]
    rfl
  · rw [mul_assoc, hg, eA]
    change _ = w i * _ * _
    field_simp [un.1, w586492]
end w258468.w163673
