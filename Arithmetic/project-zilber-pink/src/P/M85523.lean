import P.M21989
import P.M49144

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w544874
open Matrix w581521.L MvPolynomial
open w810138.F (w357546)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) (ch : N.w722121) {f : w295602 E.n ℝ → ℂ}
  {x : w295602 D.n ℝ} {x' : w295602 D'.n ℝ}

theorem w771944 {κ κ' : Type} (θ : w295602 D.n ℝ → κ → ℂ) (θ' : w295602 D'.n ℝ → κ' → ℂ) (p : κ × κ') :
    w228768 e θ θ' (w426023 e x x') p = θ x p.1 * θ' x' p.2 := by rw [w228768, w243096, w878830]
theorem w623046 {κ : Type} {s : w295602 E.n ℝ → κ → ℂ} (m : ∀ i, (fun z => s z i) ∈ E.w414667) (P : MvPolynomial κ ℂ) :
    (fun z => eval (s z) P) ∈ E.w414667 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact (w964983.P.w902096 E).algebraMap_mem a
  | add p q a b => simp only [map_add]; exact (w964983.P.w902096 E).add_mem a b
  | mul_X p i a => simp only [map_mul, eval_X]; exact (w964983.P.w902096 E).mul_mem a (m i)
theorem pull {F : w063846} (j : Fin F.n → Fin E.n) (k : ∀ z ∈ E.X, (fun i => z (j i)) ∈ F.X ∧
    F.co F.y₀ (fun i => z (j i)) = fun i => E.co E.y₀ z (j i)) {g : w295602 F.n ℝ → ℂ} (m : g ∈ F.w414667) :
    (fun z : w295602 E.n ℝ => g fun i => z (j i)) ∈ E.w414667 := by
  obtain ⟨⟨φ, d, q⟩, C, w, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ i => ξ (j i), d.comp (differentiable_pi.2 fun i => differentiable_apply (j i)).differentiableOn ?_,
    fun z b => (q _ (k z b).1).trans (congrArg φ (k z b).2)⟩, |C|, w, fun z b => (c _ (k z b).1).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (add_le_add le_rfl
        ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => norm_le_pi_norm z (j i))) w)
      (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) w) (abs_nonneg C))⟩
  rintro _ ⟨z, b, rfl⟩
  exact ⟨_, (k z b).1, (k z b).2⟩
include h
theorem w609506 {C : ℝ} {k : ℕ} (c : ∀ y ∈ E.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    ‖f (w426023 e x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (c _ ((w719340 h x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (w484171 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
include ch
theorem w397338 {g : w295602 D.n ℝ → ℂ} (m : g ∈ D.w414667) : (fun z : w295602 E.n ℝ => g fun i => z (e (.inl i))) ∈ E.w414667 :=
  pull (fun i => e (.inl i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := w133794 e z
    have := (w719340 h u v).1 b
    rw [w378067 h ch this.1 this.2, w243096, w243096]
    exact ⟨this.1, rfl⟩) m
theorem w971959 {g : w295602 D'.n ℝ → ℂ} (m : g ∈ D'.w414667) : (fun z : w295602 E.n ℝ => g fun i => z (e (.inr i))) ∈ E.w414667 :=
  pull (fun i => e (.inr i)) (fun z b => by
    obtain ⟨u, v, rfl⟩ := w133794 e z
    have := (w719340 h u v).1 b
    rw [w378067 h ch this.1 this.2, w878830, w878830]
    exact ⟨this.2, rfl⟩) m
theorem w166887 (m : f ∈ E.w414667) (b' : x' ∈ D'.X) : (fun x => f (w426023 e x x')) ∈ D.w414667 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => w426023 e ξ (D'.co D'.y₀ x'), d.comp (w155421.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (q _ ((w719340 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (w378067 h ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (w609506 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨w426023 e x x', (w719340 h x x').2 ⟨b, b'⟩, w378067 h ch b b'⟩
theorem w340454 (m : f ∈ E.w414667) (b : x ∈ D.X) : (fun x' => f (w426023 e x x')) ∈ D'.w414667 := by
  obtain ⟨⟨φ, d, q⟩, C, k, c⟩ := m
  refine ⟨⟨φ ∘ fun ξ => w426023 e (D.co D.y₀ x) ξ, d.comp (w155421.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (q _ ((w719340 h x x').2 ⟨b, b'⟩)).trans (congrArg φ (w378067 h ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (w609506 h c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨w426023 e x x', (w719340 h x x').2 ⟨b, b'⟩, w378067 h ch b b'⟩
variable (lv : F.w249175) {M k : ℕ} (h3 : 3 ∣ M) (m : E.w387038 M k f)
include lv h3 m
theorem w806603 {γ δ} (g : γ ∈ D.w499190 M) (g' : δ ∈ D'.w499190 M) (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (w426023 e (v089970 γ x) (v089970 δ x')) = (D.w825404 (w656176 ℂ γ) x * D'.w825404 (w656176 ℂ δ) x') ^ k * f (w426023 e x x') := by
  rw [← w055416, ← w649772 h ch b b', ← w957479]
  exact m.2 _ ((w005403 h lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((w719340 h x x').2 ⟨b, b'⟩)
theorem w720207 (cn : w964983.w731612) (b' : x' ∈ D'.X) : D.w387038 M k fun x => f (w426023 e x x') :=
  ⟨w166887 h ch m.1 b', fun γ g x b => by
    have := w806603 h ch lv h3 m g (one_mem _) b b'
    rwa [v286093.v834731, w533388, w964983.P.w827375 cn b', mul_one] at this⟩
theorem w008843 (cn : w964983.w731612) (b : x ∈ D.X) : D'.w387038 M k fun x' => f (w426023 e x x') :=
  ⟨w340454 h ch m.1 b, fun γ g x' b' => by
    have := w806603 h ch lv h3 m (one_mem _) g b b'
    rwa [v286093.v834731, w533388, w964983.P.w827375 cn b, one_mul] at this⟩
omit h ch lv h3 m

theorem w824638 (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) (base : w006228) (w095070 : w288750) : w232284 := by
  intro D D' E e h M κ κ' _ _ θ 𝒯 θ' w942810 m0 w894543 B B' W
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 w894543
    obtain ⟨T, hT, rfl⟩ := (w095070 E M _ Θ 𝒮 m0 w894543 A W).2 cl
    obtain ⟨k, w450000, w338389⟩ := B.full
    obtain ⟨k', w805103, w202373⟩ := B'.full
    obtain ⟨l, -, w864189⟩ := A.full
    have key : ∀ F ∈ T, ∀ p : κ × κ', ∃ G ∈ w357546 (w228768 e θ θ'), ∀ x ∈ D.X, ∀ x' ∈ D'.X, (F (w426023 e x x') = 0 → G (w426023 e x x') = 0) ∧
        (θ x p.1 ≠ 0 → θ' x' p.2 ≠ 0 → G (w426023 e x x') = 0 → F (w426023 e x x') = 0) := fun F hF p => by
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have w357546 : E.w387038 M (l * (j * (k * k'))) fun u => eval (Θ u) (P ^ (k * k')) := (w864189 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩
      have f1 := w357546
      have f2 := w357546
      rw [show l * (j * (k * k')) = k * (l * j * k') by ring] at f1
      rw [show l * (j * (k * k')) = k' * (l * j * k) by ring] at f2
      obtain ⟨N, Q, R, ho, q⟩ := w406886.w597172 D.X D'.X θ θ' (fun p q => eval (Θ (w426023 e p q)) (P ^ (k * k'))) (l * j * k') (l * j * k)
        (fun q hq => (w338389 _ _).1 (w720207 h ch lv w894543 f1 cn hq))
        fun p hp => (w202373 _ _).1 (w008843 h ch lv w894543 f2 cn hp)
      refine ⟨_, ⟨l * j * k' + l * j * k, ∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i),
        IsHomogeneous.sum _ _ _ fun i _ => (ho i).1.rename_isHomogeneous.mul (ho i).2.rename_isHomogeneous,
        fun _ => trivial, rfl⟩, fun x b x' b' => ?_⟩
      have : eval (w228768 e θ θ' (w426023 e x x')) (∑ i, rename (fun a => (a, p.2)) (Q i) * rename (fun a => (p.1, a)) (R i)) =
          θ' x' p.2 ^ (l * j * k') * θ x p.1 ^ (l * j * k) * eval (Θ (w426023 e x x')) P ^ (k * k') := by
        rw [← map_pow, show eval (Θ (w426023 e x x')) (P ^ (k * k')) = _ from q x b x' b', map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, eval_rename, eval_rename, show (w228768 e θ θ' (w426023 e x x') ∘ fun a => (a, p.2)) = θ' x' p.2 • θ x from
          funext fun a => (w771944 θ θ' _).trans (mul_comm _ _), show (w228768 e θ θ' (w426023 e x x') ∘ fun a => (p.1, a)) = θ x p.1 • θ' x' from
          funext fun a => w771944 θ θ' _, w406886.w145791 (ho i).1, w406886.w145791 (ho i).2]
        ring
      simp only [this]
      exact ⟨fun z => by rw [z, zero_pow (mul_pos w450000 w805103).ne', mul_zero], fun u v z =>
        eq_zero_of_pow_eq_zero ((mul_eq_zero.1 z).resolve_left (mul_ne_zero (pow_ne_zero _ v) (pow_ne_zero _ u)))⟩
    choose! G hG w659517 using key
    refine ⟨{g | ∃ F ∈ T, ∃ p, g = G F p}, by rintro _ ⟨F, a, p, rfl⟩; exact hG F a p, Set.ext fun z => and_congr_right fun b => ?_⟩
    obtain ⟨x, x', rfl⟩ := w133794 e z
    obtain ⟨c, c'⟩ := (w719340 h x x').1 b
    refine ⟨by rintro t _ ⟨F, a, p, rfl⟩; exact (w659517 F a p x c x' c').1 (t F a), fun t F a => ?_⟩
    obtain ⟨i, u⟩ := Function.ne_iff.1 (B.model.ne x c)
    obtain ⟨i', u'⟩ := Function.ne_iff.1 (B'.model.ne x' c')
    exact (w659517 F a (i, i') x c x' c').2 u u' (t _ ⟨F, a, _, rfl⟩)
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F a => ?_, rfl⟩, Set.Subset.antisymm ?_ (v286093.w828154 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT a
      refine w623046 (s := w228768 e θ θ') (fun p => ?_) P
      have u := w397338 h ch (B.w499379 p.1)
      have v := w971959 h ch (B'.w499379 p.2)
      exact w964983.P.w887782 ((w964983.P.w902096 E).mul_mem (x := fun z => θ (fun i => z (e (.inl i))) p.1)
        (y := fun z => θ' (fun i => z (e (.inr i))) p.2) u v) fun _ _ => rfl
    · rintro _ ⟨γ, g, z, ⟨b, t⟩, rfl⟩
      obtain ⟨α, a, β, a', rfl⟩ := (w005403 h lv w894543 γ).1 g
      obtain ⟨x, x', rfl⟩ := w133794 e z
      obtain ⟨c, c'⟩ := (w719340 h x x').1 b
      have d := v286093.w688049 (((lv D M).1 α).1 a).1 c
      have d' := v286093.w688049 (((lv D' M).1 β).1 a').1 c'
      obtain ⟨s, -, hs⟩ := (B.sep x c _ d).2 ⟨α, a, rfl⟩
      obtain ⟨s', -, hs'⟩ := (B'.sep x' c' _ d').2 ⟨β, a', rfl⟩
      rw [w055416]
      refine ⟨(w719340 h _ _).2 ⟨d, d'⟩, fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      have : w228768 e θ θ' (w426023 e (v089970 α x) (v089970 β x')) = (s * s') • w228768 e θ θ' (w426023 e x x') := funext fun p => by
        rw [Pi.smul_apply, w771944, w771944, hs, hs']
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      simp only [this, w406886.w145791 hP]
      exact mul_eq_zero_of_right _ (t _ hF)

end w581521.w234091.w544874
