import P.M47962
import P.M32103
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open w293723 (w564480 w875043)
variable {ν μ : Fin l → ℤ} {Λ : v574918 l} {g g' : w427199 n R} {A : Subring R} {ϖ : Rˣ}

theorem w573136 (ν) (ϖ : Rˣ) : H.w857491 (-ν) ϖ * H.w857491 ν ϖ = 1 := mul_eq_one_comm.1 (v011509.w082909 ν ϖ)
theorem w166664 : w564480 H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.w857491 ν ϖ = H.w857491 ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, v011509.w082909, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, w573136, one_mul]⟩
variable (H Λ A ϖ ν) in
def w990568 : Submonoid (w427199 n R) where
  carrier := {g | w564480 H Λ A ϖ ν g}
  one_mem' := w166664.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := w166664.1 a; let ⟨w747348, _, w583709, w462446⟩ := w166664.1 b
    w166664.2 ⟨mul_mem a1 w747348, _, mul_mem a2 w583709, by rw [mul_assoc, w462446, ← mul_assoc, a3, mul_assoc]⟩
theorem w988508 {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ w990568 H ν Λ A ϖ := ⟨w808477 hi h ha, by rw [w382173, mul_assoc, w573136, mul_one, dotProduct_neg]; exact w808477 hi h hb⟩
theorem w647682 : G H (w095070 Λ ν) A ≤ w990568 H ν Λ A ϖ := fun _ h =>
  w166664.2 ⟨w359530 inf_le_left h, _, w359530 inf_le_left h, v011509.w396951 h (fun _ a => a.2) ϖ⟩
theorem w250710 (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : w938593 H Λ A ρ ≤ w990568 H ν Λ A ϖ :=
  w185369 fun i a b _ c => w988508 a b.1 c (mul_mem (v011509.w910959 h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem w161820.w567566 (γ : w161820 H R) (h : g ∈ w990568 H ν Λ A ϖ) : ∃ g' ∈ w990568 H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := w166664.1 h
  obtain ⟨g', w747348, w583709, w462446⟩ := γ.w086024 a1
  obtain ⟨y', c1, c2, -⟩ := γ.w086024 a2
  exact ⟨g', w166664.2 ⟨w747348, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, w462446, one_mul]⟩, w583709, w462446⟩
theorem w753623.w710985 [IsLocalRing A] (γ : w753623 H A) (δ : w112899 H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : w875043 H Λ A ϖ μ g) :
    ∃ μ', w773707 H Λ μ μ' ∧ ∃ k ∈ w990568 H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.w857491 μ' ϖ * k' := by
  obtain ⟨_, w450000, k', w475049, rfl⟩ := hg
  obtain ⟨k, w456038, rfl⟩ := v011509.w036939 γ.two w450000
  obtain ⟨ρ, r1, r2, -⟩ := γ.w739279.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.w739279.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, w624511⟩, y, w223984, v, v1, y2, rfl⟩ := γ.w716071 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) w456038
  obtain ⟨μ', hμ⟩ := v011509.v757872 w μ
  obtain ⟨-, z, w617143, w020316⟩ := w166664.1 (mul_mem (Submonoid.mem_comap.1 (γ.v569334 δ (IsLocalRing.residue A) (M := (w990568 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (w124579 A.subtype γ.two i c ▸ w988508 a b c.2 (by
      have := mul_mem (v011509.w910959 h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => w647682 (v011509.w498036 γ.two (w202949 a))) w223984 y2)) (w250710 h e2 (v011509.w459426 γ.two v1)))
  refine ⟨μ', ⟨_, w624511, hμ⟩, _, w250710 h r2 (v011509.w459426 γ.two u1), _, mul_mem (mul_mem (v011509.w498036 γ.two s1) w617143) w475049, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), w020316, ← mul_assoc, mul_assoc _ _ (H.w857491 μ ϖ),
    (w026570 A.subtype s2).w857491 hμ]
  simp only [mul_assoc]

theorem v364617.le {c c' : ℕ} (h : v364617 c' A) (e : c ≤ c') : v364617 c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem w087195 (w133764 : w800042) : w293723.w195121 := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.w858857
  obtain ⟨c', -, h2⟩ := w133764 n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ w269440 ok μ ν b m w247127 w187560 => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.v791575
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, w875043 H Λ O.toSubring ϖ ν (H.w857491 ν' ϖ) → w773707 H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, w875043 H Λ O.toSubring ϖ ν g → ∃ η, w773707 H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        w875043 H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, w456038, k', w475049, rfl⟩
      obtain ⟨η, a, d⟩ := σ.v202846 Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.w920689 a
      obtain ⟨s', w624511, w886459, -⟩ := γ'.w086024 s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, v011509.w414510 q z⟩, _, mul_mem w456038 s1, _,
        mul_mem w624511 w475049, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, w886459, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.w857491 ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ w269440 (ok.le le_add_self) _ (w202949 (v011509.w821735 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := w269440
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.w710985 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, w560602⟩ := nb (-ν) _ w187560
  have w450000 : H.w857491 ν ϖ * k * H.w857491 (-ν) ϖ ∈ w990568 H ν Λ O.toSubring ϖ :=
    w166664.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, w573136, mul_one]⟩
  obtain ⟨r, r1, r2, w080042⟩ := γ'.w567566 w450000
  have w531508 : r * b * H.w857491 ν ϖ = H.w857491 (ν + μ') ϖ * y := by
    rw [← w571527, ← one_mul (_ * y), ← w080042, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.w857491 (-ν) ϖ), ← mul_assoc (H.w857491 (-ν) ϖ),
      w573136, one_mul, mul_assoc _ k, ← mul_assoc k, ← w560602, ← mul_assoc (H.w857491 ν ϖ), ← mul_assoc (H.w857491 ν ϖ), v011509.w082909, one_mul]
  obtain ⟨μ'', w747348, t, w583709, z, w462446, w810668⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, w456038, k', w475049, rfl⟩ := w247127
    exact ⟨_, mul_mem r1.1 w456038, k', w475049, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ w990568 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.w857491 η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.w857491 ν ϖ = H.w857491 (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.w567566 p
    obtain ⟨-, y', w223984, y2⟩ := w166664.1 t1
    refine ⟨_, mul_mem w223984 a3, ?_⟩
    rw [sub_eq_neg_add, ← w571527, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← w531508, e]
    simp only [← mul_assoc t', ← mul_assoc (H.w857491 (-η) ϖ), t2, w573136, one_mul]
  obtain ⟨y', w223984, y2⟩ := q w583709 w810668
  obtain ⟨y'', w501625, w822701, -⟩ := γ'.w086024 w223984
  obtain ⟨s, s1, s2⟩ := γ.w920689 (σ.w492761 (Λ := Λ) (ν := ν + μ') (σ.w793683 (p := (· ≤ 1)) a1.symm m1) (σ.w793683 (p := (· ≤ 1)) w747348.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, w462446, y'', w501625, by rw [y2, mul_assoc, w822701, mul_one]⟩))
  obtain ⟨s', w624511, w886459, -⟩ := γ'.w086024 (w359530 inf_le_left s1)
  have w623347 : r * b = t * s * H.w857491 μ' ϖ * (s' * z) := by rw [w810668, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, w886459, one_mul]
  have w355749 := mul_mem w583709 (w647682 s1)
  exact ⟨μ', _, _, _, γ.w920689 a1, w450000, w355749, w166664.2 ⟨mul_mem w624511 w462446, by simpa only [add_sub_cancel_right] using q w355749 w623347⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← w623347, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem w415602 (w522630 : w602351) : w293723.w810433 := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.w858857
  obtain ⟨c', -, h2⟩ := w522630 n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have w790841 : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : w427199 n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ w990568 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, w647682 (w202949 ?_)⟩
    exact (w935568 fun ν u a b => Submonoid.mem_comap.2 (w956639 C ν u ▸ w553200 ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, w042049, w182631⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, w747348, w583709, w462446, w810668⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, w124579 _ t2, w583709]; simp [mul_assoc], by rw [map_mul, w124579 _ t2, w462446]; simp [v757584],
      mul_mem (w988508 p1 p2 (mul_mem (cm _ w042049) w790841) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ w182631) w790841)) w810668⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : w427199 n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, w689330, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := w747348 a j
    rw [List.length_cons]; omega

end w581521.w476069
