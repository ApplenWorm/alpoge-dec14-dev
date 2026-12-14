import P.M40222

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open v568754 (v795964)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {B₀ : w196953 D.L D.y₀}

theorem w005415 (h : w775528 D l r τ B q) {B' : ℕ} (k : B ≤ B') : w775528 D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, w560602, w531508⟩, b, ⟨ζ, Z, c1, c2, w915672⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (w560602 i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, w531508⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, w915672⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (w477217 hy.1 v))⟩⟩
theorem w273401 : w977481 (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem w219200 (A : Matrix ι ι ℤ) : (w977481 A)ᴴ = (w977481 A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem w786746 {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem w324236 {H : Matrix ι ι ℂ} (h : w932335 v888293.toSubring H) : w932335 v888293.toSubring (w804872 H) :=
  fun i j => mul_mem (v888293.inv_mem (ofNat_mem v888293 2)) (sub_mem (h.mul h i j) (h i j))
theorem w456557 {H : Matrix ι ι ℂ} (h : w932335 v888293.toSubring H) (M : Matrix ι ι ℤ) : (w804872 H * w977481 M * w804872 H + (1 - w804872 H)).det ∈ v888293 :=
  w932335.det (S := v888293.toSubring) fun i j => add_mem (((w324236 h).mul (w202140 _ M)).mul (w324236 h) i j)
    (sub_mem (map_one (w977481 (ι := ι)) ▸ w202140 _ 1 i j) (w324236 h i j))
end

section
variable (h : w775528 D l r τ B q) (hB : w012146 D.L D.y₀ D.y₀ B₀) {𝒥 : w295602 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : w704041 l τ B₀ p b 𝒥 C)
  (hy : y ∈ w409063 D (w093127 l))
include hB
theorem w295277 {γ : w473129 D.n} (a : γ ∈ D.w499190 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.v426578 D)) (Fin (W.v426578 D)) ℂ,
    w977481 γ.1 * v795964 D B₀ x = v795964 D B₀ (v089970 γ x) * u ∧ u.det = D.w825404 (v930430 D γ) x :=
  w677719 hB hx (w964983.P.w611667 (v905798 a)).1 ((w964983.P.w611667 (v905798 a)).2.2 x hx)
theorem w208555 {γ : w473129 D.n} (a : γ ∈ D.w499190 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((v795964 D B₀ (v089970 γ y))ᴴ * w825663 D.L ℂ * v795964 D B₀ (v089970 γ x)).det *
    D.w825404 (v930430 D γ) x * star (D.w825404 (v930430 D γ) y) = ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ x).det := by
  obtain ⟨u, u1, w780697⟩ := w295277 hB a hx
  obtain ⟨u', w179229, w345149⟩ := w295277 hB a hy
  rw [← w780697, ← w345149]
  exact w786746 (by rw [w219200]; exact w924887 (v905798 a)) u1 w179229
theorem w709742 {γ : w473129 D.n} (a : γ ∈ D.w499190 3) (hx : x ∈ D.X) : D.w825404 (v930430 D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((w208555 hB a hx hx).trans_ne (w332387 hB hx).1))
omit hB in
theorem w828014 (a : w682678 h 3) (hx : x ∈ w409063 D (w093127 l)) : w977481 a.1.2.1 * w073643 (τ x) = w073643 (τ (v089970 a.1.1 x)) * w810138.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, w961876 _ (v458770 h hx)]
include P hy
theorem w344779 : ∃ φ : w682678 h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ w409063 D (w093127 l),
    𝒥 (v089970 a.1.1 x) * (w810138.den a.1.2.1 (τ x)).det ^ b = φ a * (D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : w682678 h 3, ∀ x ∈ w409063 D (w093127 l), v089970 a.1.1 x ∈ w409063 D (w093127 l) := fun a x => w047201 a.2.1 a.2.2.2.1
  have w271445 : ∀ a : w682678 h 3, ∀ x ∈ w409063 D (w093127 l), D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (w709742 hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : w682678 h 3 → w295602 D.n ℝ → ℂ, ∀ a, ∀ x ∈ w409063 D (w093127 l),
      𝒥 (v089970 a.1.1 x) * (w810138.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (v089970 a.1.1 x) * (w810138.den a.1.2.1 (τ x)).det ^ b / (D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (w271445 a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ w409063 D (w093127 l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have w475049 := w786746 (K := J (Fin g) ℂ) (by
      rw [w219200, ← w810138.w994896.w425287, ← w273401, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (w828014 h a hx) (w828014 h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have w694113 := congrArg star (c0 a y hy)
    have w033666 := w688940 h hx hy
    rw [(w183838 (v458770 h hy).1).1, (w183838 (v458770 h (fx a y hy)).1).1] at w475049
    rw [← w832667] at w033666
    simp only [star_mul', star_pow] at w694113
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b w033666)) ?_
    nth_rw 1 [← e2]
    rw [← w475049, ← w208555 hB a.2.1 hx.1 hy.1]
    linear_combination (w810138.den a.1.2.1 (τ x)).det ^ b * star (w810138.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((v795964 D B₀ (v089970 a.1.1 y))ᴴ * w825663 D.L ℂ * v795964 D B₀ (v089970 a.1.1 x)).det ^ p * (star (𝒥 (v089970 a.1.1 y)) *
        star (w810138.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x) * w694113)
  have c2 : ∀ a, ∀ x ∈ w409063 D (w093127 l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have w915672 : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (w271445 (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, w596803, (((w465531 g).2.1 a'.1.2).2 _ (v458770 h hy)).2,
      ← a'.2.2.2.2 y hy, show v930430 D (a.1.1 * a'.1.1) = v930430 D a.1.1 * v930430 D a'.1.1 from w283727 _ _, w964983.P.w984706 w172982 w337615 hy.1
        (w964983.P.w611667 (v905798 a'.2.1)).1 ((w964983.P.w611667 (v905798 a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (w810138.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (v089970 a'.1.1 y) * D.w825404 (v930430 D a.1.1) (v089970 a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← w915672, one_mul, one_mul])⟩, w915672⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem v048702 (s1 : w932335 v888293.toSubring (v926915 D.L (v337716 y))) (s2 : w932335 v888293.toSubring (I • v708981 (w040329 (τ y)))) (a : w682678 h 3)
    (hx : x ∈ w409063 D (w093127 l)) : 𝒥 (v089970 a.1.1 x) * (w810138.den a.1.2.1 (τ x)).det ^ b = D.w825404 (v930430 D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := w344779 h hB P hy
  have g2 := w073868 (v458770 h hy)
  rw [← w832667] at g2
  have p1 := (w957593 D y).symm.trans (w332387 hB hy.1).2
  have p2 := w592602 (v458770 h hy)
  generalize v926915 D.L (v337716 y) = H, I • v708981 (w040329 (τ y)) = H' at s1 s2 p1 p2
  have w905775 : ∀ a : w682678 h 3, φ a * (w804872 H * w977481 a.1.1.1 * w804872 H + (1 - w804872 H)).det ^ p = (w804872 H' * w977481 a.1.2.1 * w804872 H' + (1 - w804872 H')).det ^ b ∧
      (w804872 H' * w977481 a.1.2.1 * w804872 H' + (1 - w804872 H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, w780697⟩ := w295277 hB a.2.1 hy.1
    have f := w047201 a.2.1 a.2.2.2.1 hy
    have e1 := w980206 (w332387 hB hy.1).1 p1 (w977481 a.1.1.1)
    have e2 := w980206 g2 p2 (w977481 a.1.2.1)
    have w694113 := w688940 h f hy
    rw [← w832667] at w694113
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, w780697] at e1
    rw [w828014 h a hy, ← Matrix.mul_assoc (w805591 _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero w694113 (((w465531 g).2.1 _).2 _ (v458770 h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (w810138.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((v795964 D B₀ y)ᴴ * w825663 D.L ℂ * v795964 D B₀ (v089970 a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((w905775 a).1.trans_ne (w905775 a).2)
  have g1 := pow_mem (w582930 (A := fun m : ℤ => w977481 (a ^ m).1.1.1) (w682511 ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (w682678 h 3).subtype)) (γ := a) (((w229411 D 3).1 _).1 a.2.1).2) (w804872 H) (w804872 H) (1 - w804872 H)) p
  have w731638 := pow_mem (w582930 (A := fun m : ℤ => w977481 (a ^ m).1.2.1) (w682511 ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (w682678 h 3).subtype)) (γ := a) a.2.2.1) (w804872 H') (w804872 H') (1 - w804872 H')) b
  have i := w221963 (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (w905775 (a ^ m)).1) w731638)
  have z : φ a ∈ v888293 := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (w905775 a).1)
    (v888293.div_mem (pow_mem (w456557 s2 _) b) (pow_mem (w456557 s1 _) p))
  have := small i fun σ => by
    have := w429370 z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem w789438 (k : w738794) (w293067 : w810138.w883958) (nu : w181703) (w398810 : w264673) (w652651 : w047011) (sp : w194740) (w456816 : w335350) (w292208 : w797037) : w569026.w775104 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, w499379 h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 w915672 x hx => ?_⟩
    replace h := w005415 h (Nat.le_add_right B (w825663 D.L ℤ).det.natAbs)
    have w456038 : |(w825663 D.L ℤ).det| ≤ (B + (w825663 D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := w964983.P.v761929 (D := D)
    obtain ⟨C', P⟩ := w839649 h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (w481204 w456816 w292208 n g q).choose_spec D l r τ _ n1 s1 w456038 h x hx
    obtain ⟨_, _, _, -, t⟩ := (w573453 w293067 nu w398810 w652651 sp n g q).choose_spec D l r τ _ n1 s1 w456038 h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact v048702 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, w915672⟩ hx⟩

end w581521.w926680.R
