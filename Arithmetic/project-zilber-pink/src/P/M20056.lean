import P.M76108
import P.M64142
import P.M13423
import P.M12715
import P.M15518

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.Std
open Matrix Complex Filter Topology w581521.w926680
open W (w225675 w093127 w039537 w921278 w739545 w409063 w056596 w997872 w945785 w710748 v699051 w748115 w213904 w467740)
open w964983 (v930430 w731612 w379299)
open L (w656176)
open L (w932100 w261683 w381899 w229411 w619373)
open W (w137743)
open w964983.P (w293054 w893910 w744003 w088943)
variable {D₀ D D' : w063846} {γ : w473129 D.n} {x y : w295602 D.n ℝ} {l t α : w427199 D.n ℚ} {B Z : ℕ}

theorem w269038 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : w748115 D₀ D' ι' N X) {t₀ : w427199 D₀.n ℚ}
    {t' : w427199 D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ w137743 D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ w137743 D', ω * t' = t' * ω) (e : g * w343542 ι' = w343542 ι)
    (h : ∀ ω ∈ w137743 D', ∃ ω' ∈ Submodule.span ℝ (w093127 '' w137743 D), g * w093127 ω = ω' * g) : w343542 t * g = g * w343542 t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((w343542 t * g - g * w343542 t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * w343542 t = w343542 t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (w343542 t))
      (LinearMap.mulLeft ℝ (w343542 t)))).2 (Set.forall_mem_image.2 fun z m => (w932100 z t).symm.trans
        ((congrArg w343542 (a.2 z m)).trans (w932100 t z))) w'
    change (w343542 t * g - g * w343542 t') *ᵥ w729349 (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show w729349 ((ω * ι') *ᵥ x) = w343542 (ω * ι') *ᵥ w729349 x from funext fun i => by simp [w729349, w343542, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← w932100, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      w932100, w932100, w932100, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * w343542 ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← w932100, ← a.1, w932100, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (w343542 t * g - g * w343542 t') *ᵥ w729349 (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show w729349 (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [w729349, e], mulVec_single_one] at this
  exact congrFun this i
theorem w721950 (a : D.v463352 D l) (e : l * l = 1) : w379299 D (w093127 l) ∧ w093127 l * w093127 l = 1 :=
  have k := (w932100 l l).symm.trans ((congrArg w343542 e).trans w261683)
  ⟨⟨⟨isUnit_det_of_right_inverse k, w381899 a.2.2⟩, a.2.2.2⟩, k⟩
theorem w763651 (cn : w731612) (tr : w975152) (gp : v508713) (st : w710748) (w357546 : w584338) (w910061 : w040726) {η : ℝ} (w512593 : 0 < η) :
    w189009 fun c D _ y t => ∃ c₁ ≤ c, w612121 c₁ η D y fun i => w093127 (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, v699051 D → D.n = m → w748115 D₀ D ι X X → w213904 D ι t₀ t → w612121 c η D (w039537 ι y₀) fun i => w093127 (t i) := fun m => by
    by_cases h : ∃ D ι X t, v699051 D ∧ D.n = m ∧ w748115 D₀ D ι X X ∧ w213904 D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, w910061⟩ := w910061 D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, w747348, w583709⟩ := w910061 D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := w098037 cn tr gp st (w744003 hy) (fun i => w093127 (t' i)) w512593 (fun i => let r := w721950 (w583709 i).1 (w583709 i).2.1
      ⟨⟨r.1.1, fun y m => (w088943 hy).ge (r.1.2 y ((w088943 hy).le m))⟩, r.2, (w583709 i).2.2.1⟩) w747348
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, w731638⟩ := w357546 D₀ D' ι' D ι _ _ _ _ C.w996675.1 a a' b b' e.symm
    have k : g *ᵥ w039537 ι' y₀ = w039537 ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.w996675.2.2.2⟩ fun i => w269038 b (d' i) (d i) g2 w731638
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem v905798 (h : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := (((w229411 D 3).1 γ).1 h).1
theorem w280287 (γ : w473129 D.n) : w343542 (w277309 γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w233726 (w857745 : w260610) (s : v699051 D) (h : γ ∈ D.w499190 3) : w656176 ℝ γ ∈ w997872 D := by
  choose A hA using (((w229411 D 3).1 γ).1 h).2
  exact w280287 γ ▸ w857745 D _ 1 s ((w229411 D 3).2 γ (v905798 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [w277309, Matrix.one_apply, this])
theorem w930779 (gp : v508713) (h : γ ∈ D.w499190 3) (g : w656176 ℝ γ ∈ w997872 D) (m : w925012 D B t l) : w925012 D B t (w277309 γ * l * w277309 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, w087246, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← w280287, show w093127 α = w343542 α from rfl, ← w932100] at k
  refine ⟨w277309 γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (w619373 γ).1)).trans a1.1, rfl,
    L.w954675.mul (L.w787498 (v905798 h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, w087246, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (w277309 γ⁻¹), show w277309 γ⁻¹ * w277309 γ = 1 from (w619373 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [w277309] using a3 p j)
theorem w842308 (h : y ∈ D.X) (v : w295602 D.n ℝ) : 0 ≤ w770535 D y v := (w964983.P.v749107 h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem w870648 {Z' : ℕ} (h : w739545 D Z y) (l : Z ≤ Z') : w739545 D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (w842308 h.1 _))⟩
theorem w720317 (h : γ ∈ D.w499190 3) (m : w739545 D Z y) : w739545 D Z (v089970 γ y) := ⟨w893910 (v905798 h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← w770535, ← w929911 (w293054 (v905798 h)), show w656176 ℝ γ *ᵥ w729349 (w684624 (γ⁻¹.1 *ᵥ a)) = w729349 (w684624 (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [w729349, w684624, mulVec, dotProduct], e] at this⟩
theorem w968455 (w595371 : w738794) (nm : w181703) : w741866 fun c D => ∀ Z x y, w739545 D Z y → w056596 D 1 x y → w739545 D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (w842308 k.1 _)))
      Z.cast_nonneg
    rw [← ((w595371 D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show v974390 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.w499190 3 | w056596 D r (v089970 γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := w964983.P.w963821 (D := D) L.w764984
  obtain ⟨μ, _, w310890, -, a⟩ := v224196 h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : w473129 D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' w310890).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (v905798 m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (v089970 γ y) y]) hR)
theorem w365333 {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have w450000 : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have w456038 : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul w450000 (by omega)
  have w475049 : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have w303567 : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have w824431 : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have w353047 : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have w629055 : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have w839076 := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have w670006 : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul w450000 w456038).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), w303567, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem w488675 (cn : w731612) {Γ : Subgroup (w473129 D.n)} {k : ℕ} {u : w295602 D.n ℝ → ℂ} {c : ℝ} (h : D.w750543 u)
    (b : ∀ y ∈ D.X, w225675 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * u y) : w380327 D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (w964983.v376252 D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem w739279 (cn : w731612) (tr : w975152) (w595371 : w738794) (gp : v508713) (nm : w181703) (w357546 : w584338) (w857745 : w260610) (w821038 : w158966) (w292208 : w797037) (st : w710748)
    (w910061 : w040726) : w080545 := fun η w512593 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, w457948⟩ := w763651 cn tr gp st w357546 w910061 w512593 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, w910061⟩ := w910061 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, w821038⟩ := w821038 D₀ y₀ t₀ C n
  obtain ⟨e, w292208⟩ := w292208 n
  obtain ⟨a, -, w456816⟩ := w968455 w595371 nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l w747348 w583709 Γ Y B v k Z f w484959 p T q => ?_⟩
  obtain ⟨c₁, c1, w457948⟩ := w457948 D ι X t s l w747348 w583709
  obtain ⟨-, ⟨hy, -⟩, -, w910061⟩ := w910061 D ι X t s l w747348 w583709
  replace w821038 := w821038 D ι X t s l w747348 w583709
  replace w292208 := w292208 D X l s w747348.2.2.2.2.1
  replace w456816 := w456816 D l
  obtain ⟨p1, p2, w042049, w182631⟩ := w365333 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have w682313 := (Nat.pow_le_pow_left w182631 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have w450000 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize w039537 ι y₀ = y at *
  have w553964 := fun γ (m : γ ∈ Γ) => w233726 w857745 s (v.1 m)
  obtain ⟨-, g1, g2, -, w731638⟩ := gp D
  have w384715 : ∀ i l, w925012 D B (t i) l → ∃ α ∈ w997872 D, w093127 l * α = α * w093127 (t i) ∧ α *ᵥ y ∈ w409063 D (w093127 l) := fun i l ⟨α, m, e⟩ =>
    have e' : w093127 l * w093127 α = w093127 α * w093127 (t i) := (w932100 _ _).symm.trans ((congrArg w343542 e).trans (w932100 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show w093127 (t i) *ᵥ y = y from (w910061 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × w427199 D.n ℚ // w925012 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, w277309 γ.1 * q.1.2 * w277309 γ.1⁻¹), w930779 gp (v.1 γ.2) (w553964 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show w277309 1 * _ * w277309 1⁻¹ = _ by
        rw [inv_one, show w277309 1 = 1 from L.w533388, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show w656176 ℚ (γ.1 * δ.1) * _ * w656176 ℚ (γ.1 * δ.1)⁻¹ =
        w656176 ℚ γ.1 * (w656176 ℚ δ.1 * _ * w656176 ℚ δ.1⁻¹) * w656176 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.w283727, mul_assoc])) }
  obtain ⟨u, u1, w780697, w991243⟩ := w457948 k w450000.2.1 Γ {x | w739545 D (2 ^ a * Z) x} {q : Fin 2 × w427199 D.n ℚ // w925012 D B (t q.1) q.2} (·.1.1)
    (fun q => w093127 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := w384715 _ _ q.2
      obtain ⟨z, -, w617143, w020316⟩ := (w731638 _ a3.1).2.2.1 x m.1
      have r := (w910061 _).2.2.2.2 B _ q.2
      have r := (w721950 r.1 r.2.1).1
      have cm : Commute (w093127 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [w020316 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← w617143], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, w087246, a3⟩, w560602⟩ := w821038 _ h h1 (w870648 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, w087246.trans p1, a3⟩, e⟩, rfl, _, a2, (w932100 _ _).symm.trans ((congrArg w343542 e).trans
        (w932100 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (w842308 h2.1 _)).trans (w560602 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q w087246 x m d => by
      have r := fun i => (w910061 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, w838305, w862646⟩ := w292208 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (w870648 (w456816 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨w838305.1, w862646 i⟩, ?_, w838305.1, w838305.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 w450000.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(w087246 0).1, (w087246 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (w087246 i).1.subst (motive := fun z => w925012 D B (t z) _) (q i).2) ⟨⟨w870648 x1.1 w682313, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans w682313, z.2⟩⟩, w862646, h, h1, fun i => (w087246 i).2⟩,
    fun γ m => ⟨w553964 γ m, fun _ => w720317 (v.1 m), fun x n e => congrArg Subtype.val (w964983.P.v456095 w229411 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change w343542 (w277309 γ.1 * q.1.2 * w277309 γ.1⁻¹) * _ = _
      rw [w932100, w932100, w280287, w280287, mul_assoc, (w619373 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := w384715 _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, w488675 cn u1 w780697, fun x m => (w780697 x m).1.trans (Nat.cast_le.2 w450000.2.2), fun i l m x n z => w991243 ⟨(i, l), m⟩ x n fun _ => w456816 _ _ _ z⟩

end w581521.w569026.Std
