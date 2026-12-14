import P.M40905
import P.M12715
import P.M58449
import P.M70457
import P.M39928

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Ab
open Matrix Complex w581521.L w581521.w926680 w581521.w964983.P w581521.w569026.w708367
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 v413262 w134706)
open w964983 (v930430)
open w810138 (w300491 v460876 w143928)
open NormedSpace (exp)

theorem w073506 (P : Polynomial ℕ) : ∃ c, ∀ t, P.eval t ≤ (t + 2) ^ c := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨⟨c, a⟩, d, b⟩ := a, b
    refine ⟨c + d + 1, fun t => ?_⟩
    have := (a t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have := (b t).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [Polynomial.eval_add, pow_succ]
    nlinarith [Nat.zero_le ((t + 2) ^ (c + d) * t)]
  | monomial n a => exact ⟨a + n, fun t => by
      rw [Polynomial.eval_monomial, pow_add]; exact Nat.mul_le_mul (w962675 a t) (Nat.pow_le_pow_left (by omega) n)⟩
theorem v115716 {x y z t e c c' : ℕ} (a : x ≤ (t + 2) ^ e) (b : y ≤ (t + 2) ^ e) (d : z ≤ t) (l : (e + 2) * c ≤ c') :
    ((x : ℝ) + y + z + 2) ^ c ≤ ((t + 2 : ℕ) : ℝ) ^ c' := by
  have : 1 ≤ (t + 2) ^ e := Nat.one_le_pow _ _ (by omega)
  have : x + y + z + 2 ≤ (t + 2) ^ (e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((t + 2) ^ e * t ^ 2), Nat.mul_le_mul_right t this]
  exact_mod_cast (Nat.pow_le_pow_left this c).trans ((pow_mul _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) l))
theorem w258983 {P Q : ℕ → Prop} (a : w143928 P) (b : w143928 Q) : w143928 fun M => P M ∧ Q M :=
  let ⟨_, p, a⟩ := a; let ⟨_, q, b⟩ := b
  ⟨_, mul_pos p q, fun M m d => ⟨a M m ((dvd_mul_right _ _).trans d), b M m ((dvd_mul_left _ _).trans d)⟩⟩
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem w237539 (h : v413262 β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : v413262 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact W.w249835.mono (W.w249835.pow (a j) k) l⟩
theorem w675059 (h : v413262 β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : v413262 β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact W.w249835.mono (a i) l⟩
end
theorem w255389 {a b : ℕ} (Λ : Matrix (Fin a) (Fin b) ℚ) (z : w295602 a ℝ) (C : ℝ) (j : ℕ) :
    ∃ C' : ℝ, ∀ y, C * (1 + ‖w039537 Λ y + z‖) ^ j ≤ C' * (1 + ‖y‖) ^ j := by
  obtain ⟨A, p, e⟩ := (w343542 Λ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨|C| * (1 + A + ‖z‖) ^ j, fun y => ?_⟩
  have : ‖w039537 Λ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by
    nlinarith [norm_nonneg y, norm_nonneg z, norm_add_le (w039537 Λ y) z, mul_nonneg (norm_nonneg y) (norm_nonneg z)]) j)
      (by positivity) (abs_nonneg C)
theorem w481604 {a : ℕ} (y : w295602 a ℝ) : w039537 1 y = y := (congrArg (· *ᵥ y) w261683).trans (one_mulVec y)
open scoped Matrix.Norms.Operator in
theorem w833574 {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Λ : w427199 n ℝ →ₗ[ℝ] V) {A : w427199 n ℝ}
    (h : ∀ s : ℝ, Λ (exp (s • A)) = 0) : Λ A = 0 := by
  have := ((LinearMap.toContinuousLinearMap Λ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A (0 : ℝ))).unique
    ((hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, mul_one] at this

variable {D H : w063846} {l l' : w427199 D.n ℚ} {y z : w295602 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : w473129 D.n}
  {t : w427199 D.n ℚ} {B B' : ℕ}
theorem w035235 : w409063 D (w093127 1) = D.X := Set.ext fun y => and_iff_left (w481604 y)
theorem v905798 (h : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := (((w229411 D 3).1 γ).1 h).1
theorem w174531 (h : γ ∈ D.w499190 3) : D.v463352 D (w277309 γ) := (w229411 D 3).2 γ (v905798 h)
theorem w590317 (γ : w473129 D.n) (y : w295602 D.n ℝ) : w039537 (w277309 γ) y = v089970 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem w745033 (γ : w473129 D.n) : w277309 γ * w277309 γ⁻¹ = 1 ∧ w277309 γ⁻¹ * w277309 γ = 1 := w619373 γ
theorem w528135 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : w295602 c ℝ) : w039537 (α * β) y = w039537 α (w039537 β y) :=
  (congrArg (· *ᵥ y) (w932100 α β)).trans (mulVec_mulVec y _ _).symm
theorem w003778 (h : γ ∈ D.w499190 3) (m : y ∈ w409063 D (w093127 l)) : v089970 γ y ∈ w409063 D (w093127 (w277309 γ * l * w277309 γ⁻¹)) := ⟨w893910 (v905798 h) m.1, by
  change w039537 _ _ = _
  rw [← w590317, ← w528135, mul_assoc, (w745033 γ).2, mul_one, w528135, show w039537 l y = y from m.2]⟩
theorem w507632 (h : γ ∈ D.w499190 3) (m : w467740 D B y) : w467740 D B (v089970 γ y) := by
  simpa only [one_pow, mul_one, w590317] using w626678 (w174531 h) (w328507 _) ((congrArg (w921278 1) (inv_eq_right_inv (w745033 γ).1)).mpr (w328507 γ⁻¹.1)) m
theorem w930779 (gp : v508713) (w857745 : w260610) (s : v699051 D) (h : γ ∈ D.w499190 3) (m : w925012 D B t l) : w925012 D B t (w277309 γ * l * w277309 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((w229411 D 3).1 γ).1 h).2
  have := w857745 D _ 1 s (w174531 h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [w277309, Matrix.one_apply, this])
  exact ⟨w277309 γ * α, ⟨w846888 (w174531 h) a1, (congrArg (· ∈ w997872 D) (w932100 (w277309 γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ v481606 (w328507 _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (w277309 γ⁻¹), (w745033 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem w921753 (m : w925012 D B t l) (h : B ≤ B') : w925012 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, w278755 a.1.2.2 h⟩, a.2⟩
theorem w484330 {Γ k f} : w380327 D Γ 1 k f ↔ f ∈ D.w414667 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y := by
  simp only [w380327, w926680.v974137, w035235, mul_one, one_mul, forall_const]; rfl
theorem w917971 {g r τ q} (h : w775528 (g := g) D l r τ B q) (a : B ≤ B') : w775528 D l r τ B' q :=
  ⟨⟨h.inv.1, h.inv.2.1, w278755 h.inv.2.2.1 a, fun k => (h.inv.2.2.2.1 k).imp fun _ b => ⟨b.1, b.2.1.trans a, b.2.2⟩,
    h.inv.2.2.2.2⟩, h.lie, h.w481399.imp fun _ => Exists.imp fun _ b => ⟨b.1, fun A m => (b.2.1 A m).imp_left (le_trans' (Nat.cast_le.2 a)),
    b.2.2⟩, fun y m v e => (h.w033404 y m v e).imp_right fun b z => (b z).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 a) (w842308 m.1 v))⟩
theorem w651009 (h : w748115 H D φ B B) (a : B ≤ B') : w748115 H D φ B' B' :=
  ⟨w278755 h.1 a, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.trans (Nat.cast_le.2 a), h.2.2.2.2.2⟩
theorem w772980 {f g : w295602 D.n ℝ → ℂ} (a : D.w750543 f) (b : D.w750543 g) (k : ℕ) : D.w750543 fun y => f y * g y ^ k :=
  let ⟨u, a, a'⟩ := a; let ⟨v, b, b'⟩ := b
  ⟨fun x => u x * v x ^ k, a.mul (b.pow k), fun y m => congrArg₂ (· * · ^ k) (a' y m) (b' y m)⟩
theorem w451419 (s : v699051 D) : w651324 D 1 D 1 0 := ⟨⟨s, by simp, fun x => by simp [w611040]⟩, by simp [w481604, w035235],
  ⟨fun ω m => ⟨ω, m, by simp⟩, fun ω m => ⟨ω, m, by simp⟩⟩, 1, one_pos, by simp⟩
theorem w978337 (s : w651324 D l H φ z) : ∃ ψ : Matrix (Fin H.n) (Fin D.n) ℚ, ∀ y, w039537 ψ (w039537 φ y + z) + -w039537 ψ z = y := by
  obtain ⟨q, q0, e⟩ := s.w825663
  refine ⟨q⁻¹ • ((w825663 H.L ℚ)⁻¹ * (φᵀ * w825663 D.L ℚ)), fun y => ((congrArg (· + _) (mulVec_add _ _ _)).trans (add_neg_cancel_right _ _)).trans
    ((w528135 _ _ _).symm.trans ?_)⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, e, Matrix.mul_smul, inv_smul_smul₀ q0.ne', nonsing_inv_mul _ (w084195 H.mem).isUnit, w481604]
theorem w641148 (s : v699051 D) (b : w524132 D) (u : w651324 D l H φ z) : w524132 H := by
  obtain ⟨ω, m, n⟩ := b
  obtain ⟨ω', m', e⟩ := u.w481399.1 ω m
  obtain ⟨ψ, i⟩ := w978337 u
  refine ⟨ω', m', fun q k => (s.2 (LinearMap.ker (ω - q • 1).mulVecLin) fun x v h => ?_).elim (fun h => u.hom.1.1 ?_) fun h =>
    n q (sub_eq_zero.1 (ext_iff_mulVec.2 fun v => (h.ge trivial : v ∈ _).trans (zero_mulVec v).symm))⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at h ⊢
    rw [mulVec_mulVec, (Commute.sub_left (m x) ((Commute.one_left _).smul_left q)).eq, ← mulVec_mulVec, h, mulVec_zero]
  · obtain rfl : φ = 0 := ext_iff_mulVec.2 fun v => (h.le (show (ω - q • 1) *ᵥ φ *ᵥ v = 0 by
      rw [mulVec_mulVec, Matrix.sub_mul, e, k]; simp) : φ *ᵥ v = 0).trans (zero_mulVec v).symm
    simpa [w039537] using (i _).symm
open scoped Matrix.Norms.Operator in
theorem w755921 (a : D.v463352 D l) (b : l * l = 1) (e : w409063 D (w093127 l) ⊆ w409063 D (w093127 l')) (m : y ∈ w409063 D (w093127 l)) :
    w343542 l' * (ad D.L ℝ y * (1 + w343542 l)) = ad D.L ℝ y * (1 + w343542 l) ∧ w343542 l * w343542 l = 1 ∧ (w343542 l)ᵀ * w825663 D.L ℝ = w825663 D.L ℝ * w343542 l ∧
      Commute (w343542 l) (ad D.L ℝ y) := by
  have q : w343542 l * w343542 l = 1 := (w932100 l l).symm.trans ((congrArg w343542 b).trans w261683)
  have c : ∀ v, w343542 l *ᵥ v = v → Commute (w343542 l) (ad D.L ℝ v) := fun v h => (w381899 a.2.2 v).trans (by rw [h])
  refine ⟨ext_iff_mulVec.2 fun u => ?_, q, by rw [← mul_one (_ * _), ← q, ← mul_assoc, (v258651 a).w825663], c y m.2⟩
  have k := c ((1 + w343542 l) *ᵥ u) (by rw [mulVec_mulVec, mul_add, q, mul_one, add_comm])
  rw [← mulVec_mulVec, ← mulVec_mulVec, w605519 y, mulVec_neg, neg_inj, ← sub_eq_zero]
  generalize (1 + w343542 l) *ᵥ u = v at k
  refine w833574 (((w343542 l').mulVecLin - LinearMap.id) ∘ₗ (mulVecBilin ℝ ℝ).flip y) fun s => sub_eq_zero.2 (e ⟨?_, ?_⟩).2
  · exact w758509 (L := D.L) s v ▸ (w445618 D (s • v)).2 y m.1
  · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) (k.smul_right s).exp_right.eq).trans
      ((mulVec_mulVec _ _ _).symm.trans (congrArg _ m.2)))
open scoped Matrix.Norms.Operator in
theorem w118672 (s : v699051 D) (a : D.v463352 D l) (a' : D.v463352 D l') (b : l * l = 1) (b' : l' * l' = 1) (e : w409063 D (w093127 l) ⊆ w409063 D (w093127 l'))
    (e' : w409063 D (w093127 l') ⊆ w409063 D (w093127 l)) (m : y ∈ w409063 D (w093127 l)) : l = l' := by
  obtain ⟨p, q, k, c⟩ := w755921 a b e m
  obtain ⟨p', -, k', c'⟩ := w755921 a' b' e' (e m)
  have u := (isUnit_iff_isUnit_det _).2 (w084195 (R := ℝ) D.mem).isUnit
  have sk := fun x => eq_neg_of_add_eq_zero_left (w650301 (L := D.L) (R := ℝ) x)
  have t : w343542 l * (w343542 l' * ad D.L ℝ y) = ad D.L ℝ y := by
    have h := congrArg (·ᵀ * w825663 D.L ℝ) p
    simp only [transpose_mul, transpose_add, transpose_one, mul_assoc, k'] at h
    simp only [← mul_assoc _ (w825663 D.L ℝ), sk, neg_mul, mul_neg, neg_inj, add_mul, one_mul, k] at h
    simp only [← mul_assoc, k] at h
    simp only [mul_assoc, ← mul_add] at h
    replace h := u.mul_left_cancel h
    simp only [mul_add, mul_one] at p'
    rw [c'.eq, show ad D.L ℝ y * w343542 l' = w343542 l * ad D.L ℝ y from smul_right_injective _ (two_ne_zero' ℝ) (by
      linear_combination (norm := module) h - p'), ← mul_assoc, q, one_mul]
  have f : ∀ x ∈ D.X, w343542 l' *ᵥ x = w343542 l *ᵥ x := fun x o => by
    obtain ⟨_, ⟨v, rfl⟩, rfl, -⟩ := ((A.v424036 D).2.2.2.2 y m.1).2.2.1 x o
    have : Commute (w343542 l * w343542 l') (ad D.L ℝ (ad D.L ℝ y *ᵥ v)) := (((v258651 a').mul (v258651 a)).h _).trans (by rw [mulVec_mulVec, mul_assoc, t])
    rw [← one_mulVec (w343542 l' *ᵥ _), ← q, ← mulVec_mulVec, mulVec_mulVec _ (w343542 l) (w343542 l'), mulVec_mulVec y, mulVecLin_apply, this.exp_right.eq,
      ← mulVec_mulVec, ← mulVec_mulVec, show w343542 l' *ᵥ y = y from (e m).2, show w343542 l *ᵥ y = y from m.2]
  let U : w508236 D.n :=
    { carrier := {w | ∀ x ∈ D.X, w729349 w ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0}
      zero_mem' x _ := by simp [w729349, dotProduct]
      add_mem' := fun {v w} g h x o => by
        rw [show w729349 (v + w) = w729349 v + w729349 w from funext fun _ => Rat.cast_add _ _, add_dotProduct, g x o, h x o, add_zero]
      smul_mem' r w h x o := by rw [w210580, smul_dotProduct, h x o, smul_zero] }
  refine (s.2 U fun v w h x o => ?_).elim (fun h => ext_iff_mulVec.2 fun v => sub_eq_zero.1 (h.le fun x o => ?_)) fun h =>
    (s.1 (eq_zero_of_mulVec_eq_zero (w084195 D.mem) (funext fun i => ?_))).elim
  · rw [← w412362, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, sk, neg_mulVec, dotProduct_neg, neg_eq_zero, ← mulVec_mulVec]
    exact w833574 (dotProductBilin ℝ ℝ (w729349 w) ∘ₗ (w825663 D.L ℝ).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun r =>
      h _ (w758509 (L := D.L) r (w729349 v) ▸ (w445618 D (r • w729349 v)).2 x o)
  · rw [show w729349 (l *ᵥ v - l' *ᵥ v) = w729349 (l *ᵥ v) - w729349 (l' *ᵥ v) from funext fun _ => Rat.cast_sub _ _, ← w506176, ← w506176, sub_dotProduct,
      ← vecMul_transpose, ← vecMul_transpose (w343542 l'), ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k, k',
      ← mulVec_mulVec, ← mulVec_mulVec, f x o, sub_self]
  · simpa [w729349, dotProduct, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)] using (h.ge trivial : Pi.single i 1 ∈ U) _ w350410
theorem w343873 (h : w277309 γ * l = l * w277309 γ) : w277309 γ * l * w277309 γ⁻¹ = l := by rw [h, mul_assoc, (w745033 γ).1, mul_one]
theorem w067924 (s : v699051 D) (a : D.v463352 D l) (b : l * l = 1) (h : γ ∈ D.w499190 3) (e : v089970 γ '' w409063 D (w093127 l) = w409063 D (w093127 l)) (m : y ∈ w409063 D (w093127 l)) :
    w277309 γ * l = l * w277309 γ := by
  have c : ∀ A, w277309 γ⁻¹ * (w277309 γ * A) = A := fun A => by rw [← mul_assoc, (w745033 γ).2, one_mul]
  have := w118672 s a (w846888 (w846888 (w174531 h) a) (w174531 (inv_mem h))) b (by
    rw [mul_assoc, mul_assoc, mul_assoc, c, ← mul_assoc l, b, one_mul, (w745033 γ).1])
      (e.ge.trans (Set.image_subset_iff.2 fun x o => w003778 h o)) (fun x o => e.le ⟨_, by
        simpa only [mul_assoc, c, inv_inv, (w745033 γ).2, mul_one] using w003778 (inv_mem h) o, by
          rw [← w964983.P.w963817, mul_inv_cancel, w964983.P.v834731]⟩) m
  rw [← mul_one (_ * l), ← (w745033 γ).2, ← mul_assoc, ← this]
theorem w912113 {M N : ℕ} (d : M ∣ N) : D.w499190 N ≤ D.w499190 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem w441847 {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : w816164 D (D.w499190 M) (M ^ D.n ^ 2) := by
  have : NeZero M := ⟨p.ne'⟩
  have e : D.w499190 M = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.w499190 3 := Subgroup.ext fun γ => by
    have : w217210 M γ.1 1 ↔ γ ∈ (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker := by
      rw [MonoidHom.mem_ker, Units.ext_iff, ← Matrix.ext_iff]
      refine forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm.trans (eq_comm.trans (Eq.congr_right ?_))
      simp [one_apply]
    exact ⟨fun h => ⟨this.1 (((w229411 D M).1 γ).1 h).2, w912113 d h⟩, fun h => ((w229411 D M).1 γ).2 ⟨v905798 h.2, this.2 h.1⟩⟩
  rw [w816164, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]

end w581521.w569026.Ab
