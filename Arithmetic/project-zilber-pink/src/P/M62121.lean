import P.M25189
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w581521.w406886
open Matrix w581521.L MvPolynomial
variable {D D' : w063846}

theorem w457470 {n n' : ℕ} (x : w295602 n ℝ) (x' : w295602 n' ℝ) : v337716 (w426023 x x') = w426023 (v337716 x) (v337716 x') := w626122 x x' fun t : ℝ => (t : ℂ)
theorem w621325 {n n' : ℕ} (c : ℂ) (x : w295602 n ℂ) (x' : w295602 n' ℂ) : c • w426023 x x' = w426023 (c • x) (c • x') := ((w900012 ℂ).map_smul c (x, x')).symm
theorem w541725 {n n' : ℕ} {A : w427199 n ℂ} {B : w427199 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (w601501 ℂ (A, B))⁻¹ = w601501 ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (w601501 ℂ))
theorem w495680 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : (w184345 D D').w046811 (w426023 x x') = w601501 ℂ (D.w046811 x, D'.w046811 x') :=
  (congrArg (ad (w066048 D.L D'.L) ℂ) (w457470 x x')).trans (w091808 _ _)
theorem w742614 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : (w184345 D D').pm (w426023 x x') = w601501 ℂ (D.pm x, D'.pm x') := by
  have e : w601501 ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • w601501 ℂ (D.w046811 x, D'.w046811 x') - w601501 ℂ (D.w046811 x, D'.w046811 x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← w495680]; rfl
theorem w675887 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : (w184345 D D').v132842 (w426023 x x') = w601501 ℂ (D.v132842 x, D'.v132842 x') := by
  have e : w601501 ℂ (D.v132842 x, D'.v132842 x') = -((2 : ℂ)⁻¹ • (Complex.I • w601501 ℂ (D.w046811 x, D'.w046811 x') + w601501 ℂ (D.w046811 x, D'.w046811 x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← w495680]; rfl
theorem w205718 (x : w295602 D.n ℂ) (x' : w295602 D'.n ℂ) : (w184345 D D').e2 (w426023 x x') = w601501 ℂ (D.e2 x, D'.e2 x') := by
  have e : w601501 ℂ (D.e2 x, D'.e2 x') = 1 + w601501 ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • w601501 ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (w601501 ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← w091808]; rfl
theorem w211931 (ch : N.w722121) {y x : w295602 D.n ℝ} {y' x' : w295602 D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (w184345 D D').co (w426023 y y') (w426023 x x') = w426023 (D.co y x) (D'.co y' x') := by
  have e : w426023 (D.co y x) (D'.co y' x') = Complex.I • ((w601501 ℂ (D.pm x, D'.pm x') * w601501 ℂ (D.pm y, D'.pm y') +
      (1 - w601501 ℂ (D.pm x, D'.pm x')) * (1 - w601501 ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (w601501 ℂ (D.pm x, D'.pm x') *ᵥ w426023 (v337716 y) (v337716 y'))) := by
    have i := w541725 (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (w601501 ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (w601501 ℂ (D.pm x, D'.pm x') *ᵥ w426023 (v337716 y) (v337716 y')))) i.symm)
    rw [w150287, w150287, w621325]; rfl
  rw [e, ← w742614, ← w742614, ← w457470]; rfl
theorem w350410 (D : w063846) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem w378067 (ch : N.w722121) {x : w295602 D.n ℝ} {x' : w295602 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (w184345 D D').co (w184345 D D').y₀ (w426023 x x') = w426023 (D.co D.y₀ x) (D'.co D'.y₀ x') := w211931 ch (w350410 D) b (w350410 D') b'
theorem w649772 (ch : N.w722121) {x : w295602 D.n ℝ} {x' : w295602 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : w427199 D.n ℂ) (g' : w427199 D'.n ℂ) :
    (w184345 D D').w825404 (w601501 ℂ (g, g')) (w426023 x x') = D.w825404 g x * D'.w825404 g' x' := by
  have e : D.w825404 g x * D'.w825404 g' x' = (w601501 ℂ (D.v132842 D.y₀, D'.v132842 D'.y₀) * w601501 ℂ (g, g') * w601501 ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      w601501 ℂ (D.v132842 D.y₀, D'.v132842 D'.y₀) + (1 - w601501 ℂ (D.v132842 D.y₀, D'.v132842 D'.y₀))).det := by
    rw [← map_one (w601501 ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, w527365]; rfl
  rw [e, ← w675887, ← w205718, ← w378067 ch b b']; rfl
theorem w484171 {n n' : ℕ} (x : w295602 n ℝ) (x' : w295602 n' ℝ) : 1 + ‖w426023 x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖w426023 x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (w221971 n n').surjective i
    · rw [w932835]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [w932835]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem w155421 {n n' : ℕ} : Differentiable ℂ fun p : w295602 n ℂ × w295602 n' ℂ => w426023 p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (w900012 ℂ (n := n) (n' := n'))).differentiable
theorem w609506 {f : w295602 (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (w184345 D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : w295602 D.n ℝ} {x' : w295602 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (w426023 x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((w719340 x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (w484171 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem w166887 (ch : N.w722121) {f : w295602 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (w184345 D D').w414667) {x' : w295602 D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (w426023 x x')) ∈ D.w414667 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => w426023 ξ (D'.co D'.y₀ x'), d.comp (w155421.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((w719340 x x').2 ⟨b, b'⟩)).trans (congrArg φ (w378067 ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (w609506 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨w426023 x x', (w719340 x x').2 ⟨b, b'⟩, w378067 ch b b'⟩
theorem w340454 (ch : N.w722121) {f : w295602 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (w184345 D D').w414667) {x : w295602 D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (w426023 x x')) ∈ D'.w414667 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => w426023 (D.co D.y₀ x) ξ, d.comp (w155421.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((w719340 x x').2 ⟨b, b'⟩)).trans (congrArg φ (w378067 ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (w609506 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨w426023 x x', (w719340 x x').2 ⟨b, b'⟩, w378067 ch b b'⟩
theorem w806603 (ch : N.w722121) (lv : F.w249175) {M k : ℕ} (h3 : 3 ∣ M) {f : w295602 (D.n + D'.n) ℝ → ℂ} (h : (w184345 D D').w387038 M k f)
    {γ δ} (g : γ ∈ D.w499190 M) (g' : δ ∈ D'.w499190 M) {x : w295602 D.n ℝ} {x' : w295602 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (w426023 (v089970 γ x) (v089970 δ x')) = (D.w825404 (w656176 ℂ γ) x * D'.w825404 (w656176 ℂ δ) x') ^ k * f (w426023 x x') := by
  rw [← w055416, ← w649772 ch b b', ← w957479]
  exact h.2 _ ((w005403 lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((w719340 x x').2 ⟨b, b'⟩)
theorem w720207 (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) {M k : ℕ} (h3 : 3 ∣ M) {f : w295602 (D.n + D'.n) ℝ → ℂ}
    (h : (w184345 D D').w387038 M k f) {x' : w295602 D'.n ℝ} (b' : x' ∈ D'.X) : D.w387038 M k fun x => f (w426023 x x') :=
  ⟨w166887 ch h.1 b', fun γ g x b => by
    have := w806603 ch lv h3 h g (one_mem _) b b'
    rwa [v286093.v834731, w533388, w964983.P.w827375 cn b', mul_one] at this⟩
theorem w008843 (ch : N.w722121) (cn : w964983.w731612) (lv : F.w249175) {M k : ℕ} (h3 : 3 ∣ M) {f : w295602 (D.n + D'.n) ℝ → ℂ}
    (h : (w184345 D D').w387038 M k f) {x : w295602 D.n ℝ} (b : x ∈ D.X) : D'.w387038 M k fun x' => f (w426023 x x') :=
  ⟨w340454 ch h.1 b, fun γ g x' b' => by
    have := w806603 ch lv h3 h (one_mem _) g b b'
    rwa [v286093.v834731, w533388, w964983.P.w827375 cn b, one_mul] at this⟩

end w581521.w406886
