import P.M13224
import P.M75183

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w234091.w475849
open Matrix w581521.L w581521.w063846
open w581521.v286093 (w680328)
open w230523 (w277309)
theorem w067909 {n c : ℕ} (H : ∀ (W : w508236 n) X, v468098 W X → w591806 W ((X + 2) ^ c)) : ∀ (V : w508236 n) X, w591806 V X → v468098 V ((X + 2) ^ c) := by
  intro V X h
  have m : ∀ w, w ∈ ⨅ x ∈ V, v580090 x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | w684624 a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (v777704 (W := v580090 w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (w684624 a ∈ ⨅ x ∈ V, v580090 x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (v777704 (W := v580090 x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
end w581521.w234091.w475849
namespace w581521.w209888.w417231
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849
open w581521.v286093 (w680328)
attribute [local irreducible] w399838.A
set_option maxSynthPendingDepth 3
variable {D : w063846}
theorem w771377 {n s : ℕ} {M : w427199 n ℝ} (h : ∀ i j, |M i j| ≤ s) (u x : w295602 n ℝ) : ‖toBilin' M u x‖ ≤ (n * (n * s) : ℕ) * ‖u‖ * ‖x‖ := by
  have a : ∀ (f g : Fin n → ℝ) (a b : ℝ), (∀ i, |f i| ≤ a) → (∀ i, |g i| ≤ b) → |f ⬝ᵥ g| ≤ n * (a * b) := fun f g a b p q =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a * b) fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul (p i) (q i) (abs_nonneg _) ((abs_nonneg _).trans (p i)))).trans_eq (by simp))
  rw [toBilin'_apply', Real.norm_eq_abs]
  exact (a u (M *ᵥ x) ‖u‖ _ (fun i => norm_le_pi_norm u i) fun i => a (M i) x s ‖x‖ (h i) fun j => norm_le_pi_norm x j).trans_eq
    (by push_cast; ring)
open Polynomial in
theorem w714008 (ke : w399838.v683949.w220639) {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (sz : w399838.w693945.w117227 D w608293) (t₀ : w295602 D.n ℤ) (ht : ∀ i, |t₀ i| ≤ w608293) :
    ∃ c ≤ w399838.A 35 w608293, ∀ V y (B : ℕ), D.w496948 V y → w591806 V B → ∃ (l : ℤ) (w : w295602 D.n ℤ), 0 < l ∧ w684624 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • w684624 t₀ - w684624 w) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  have hn := sz.1
  obtain ⟨a, _, ha⟩ := w399838.w693945.v687841 (ke (D.n + 1) (w399838.A 1 w608293) (w399838.w693945.w641148 w774495) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)) (i := 21)
  obtain ⟨b, _, hb⟩ := ke D.n w608293 w774495 hn
  replace hb := w067909 hb
  obtain ⟨K, _, hK⟩ : ∃ K ≤ w399838.A 3 w608293, ∀ p : Fin D.n × Fin D.n, max (w825663 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs ≤ K :=
    (w399838.v683949.B.w723186 w774495 sz).elim fun _ k => ⟨_, le_rfl, fun p => max_le ((k.2 p).trans k.1)
      (w399838.w693945.v381367 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (ht _))))⟩
  have K1 : ∀ i j, |w825663 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H', H⟩ := w399838.w693945.w817717 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : w508236 (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • w684624 t₀ - p ∘ Fin.succ) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (v580090 (w825663 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (w684624 t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (w825663 D.L ℚ *ᵥ x) (p 0 • w684624 t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : w295602 (D.n + 1) ℚ) (r : ℤ) (s : w295602 D.n ℤ), p ⬝ᵥ w684624 (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ w684624 s :=
    fun p r s => Fin.sum_univ_succ _
  have w571971 : ∀ {n} (u : w295602 n ℤ), w684624 (-u) = -w684624 u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : w295602 (D.n + 1) ℚ) (s : w295602 D.n ℤ), p ⬝ᵥ w684624 (Fin.cons (t₀ ⬝ᵥ w825663 D.L ℤ *ᵥ s) (-(w825663 D.L ℤ *ᵥ s))) =
      (p 0 • w684624 t₀ - p ∘ Fin.succ) ⬝ᵥ w825663 D.L ℚ *ᵥ w684624 s := fun p s => by
    have w776711 : w825663 D.L ℚ *ᵥ w684624 s = w684624 (w825663 D.L ℤ *ᵥ s) := (v286093.w680328 _ _).symm
    have w451517 : ∀ u : w295602 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = w684624 t₀ ⬝ᵥ w684624 u := fun u => by simp [dotProduct, w684624]
    rw [e0, w776711, w451517, w571971, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have w169351 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ w825663 D.L ℤ *ᵥ s) (-(w825663 D.L ℤ *ᵥ s))) '' {a | w684624 a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(w825663 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => w236842 (K1 i) q.2
      exact Fin.cases ((w236842 K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      v777704 (W := (v580090 (p 0 • w684624 t₀ - p ∘ Fin.succ)).comap (w825663 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, w314287, d⟩, -⟩ := w924829 D V y h
  obtain ⟨u, u1, w780697⟩ := d t₀
  obtain ⟨p, p1, p2, w042049⟩ : ∃ p : w295602 (D.n + 1) ℤ, w684624 p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 w314287.ne' : (N : ℚ) ≠ 0) (v777704 (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) w169351
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (w684624 u))).2 ⟨u1, w780697⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [w571971]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 w042049)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) w042049))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩
end w581521.w209888.w417231
namespace w581521.w209888.w417231
open Matrix w581521.L w581521.w234091 w581521.w234091.w475849
attribute [local irreducible] w399838.A
set_option maxSynthPendingDepth 3
open Polynomial in
theorem w787840 : w399838.v683949.w102403 := fun ke D w608293 w774495 sz pt => by
  obtain ⟨t₀, ht, h0⟩ := pt
  replace h0 : ∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 t₀)) x := h0
  have hn := sz.1
  obtain ⟨c₁, _, pj⟩ := w714008 ke w774495 sz t₀ ht
  obtain ⟨s₀, _, hs⟩ := w399838.v683949.B.w723186 w774495 sz
  obtain ⟨K, _, hA⟩ : ∃ K ≤ w399838.A 5 w608293, ∀ u x, ‖toBilin' (w825663 D.L ℝ) u x‖ ≤ (K : ℝ) * ‖u‖ * ‖x‖ := ⟨D.n * (D.n * s₀), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    w771377 fun i j => by
      rw [show w825663 D.L ℝ i j = (w825663 D.L ℤ i j : ℤ) by simp [w825663], ← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hs (i, j)⟩
  have hK := le_refl (K : ℝ)
  obtain ⟨c, H', H⟩ := w399838.w693945.w817717 ((C K * (C D.n * (X * X)) + 1) * (X + 2) ^ c₁ + C D.n * (X * X))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at H H'
  refine ⟨c, H'.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun V y B κ P h sp w237790 ⟨a, a1, a2⟩ => ?_⟩
  replace sp := mono sp (Nat.le_add_right B κ)
  replace w237790 := w237790.trans (Nat.le_add_left κ B)
  rw [← Nat.cast_add]
  generalize B + κ = Y at sp w237790 ⊢
  obtain ⟨l, w, w702372, w247127, w187560, w850106⟩ := pj V y Y h sp
  obtain ⟨m, g, w544947, g1, -, g2⟩ := v072991 (fun a => w684624 a ∈ V ∧ ∀ i, |a i| ≤ Y) (v777704 sp fun a u v => Submodule.subset_span ⟨a, ⟨u, v⟩, rfl⟩)
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = D.n * (Y * Y) := ⟨_, rfl⟩
  replace H := H Y
  rw [← w512847] at H
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (g2 (sub_mem a1 (V.smul_mem ((K * Z + 1 : ℕ) : ℚ) w247127)))
  obtain ⟨ν, n1, w570428⟩ : ∃ ν : Fin m → ℕ, (∀ l, ν l ≤ Y) ∧
      MvPolynomial.eval (((K * Z + 1 : ℕ) : ℚ) • w684624 w + ∑ l, (ν l : ℚ) • w684624 (g l)) P ≠ 0 := by
    by_contra! z
    have := w746703 _ _ w237790 z r
    rw [hr, add_sub_cancel] at this
    exact a2 this
  obtain ⟨s, s1, s2⟩ : ∃ s : w295602 D.n ℤ, ∑ l, (ν l : ℚ) • w684624 (g l) = w684624 s ∧ ∀ i, |s i| ≤ Z :=
    ⟨fun i => ∑ l, (ν l : ℤ) * g l i, funext fun i => by simp [w684624, Finset.sum_apply], fun i =>
      (w236842 (fun l => (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (n1 l))) fun l => (g1 l).2 i).trans
        (Int.ofNat_le.2 (w512847 ▸ Nat.mul_le_mul_right _ w544947))⟩
  have w624511 : w684624 s ∈ V := s1 ▸ sum_mem fun l _ => V.smul_mem _ (g1 l).1
  rw [s1] at w570428
  have e : ∀ (k : ℤ) (u : w295602 D.n ℤ), w684624 (k • u + s) = (k : ℚ) • w684624 u + w684624 s := fun k u => funext fun i => by simp [w684624]
  have pr : ∀ x ∈ D.X, ‖x‖ ≤ -v027078 D (w729349 (w684624 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s))) x := fun x hx => by
    have e' : w729349 (w684624 (((K * Z + 1 : ℕ) * l : ℤ) • t₀ + s)) = ((K * Z + 1) * l : ℝ) • w729349 (w684624 t₀) + w729349 (w684624 s) :=
      funext fun i => by simp [w729349, w684624]
    have w747348 := hA (w729349 (w684624 s)) x
    have w583709 : ‖w729349 (w684624 s)‖ ≤ Z := (pi_norm_le_iff_of_nonneg Z.cast_nonneg).2 fun i => by
      rw [Real.norm_eq_abs, w729349, w684624, Rat.cast_intCast]; exact_mod_cast s2 i
    have w462446 := mul_le_mul_of_nonneg_right (mul_le_mul hK w583709 (norm_nonneg _) K.cast_nonneg) (norm_nonneg x)
    have w810668 := h0 x hx
    have w623347 := mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast w702372 : (1 : ℝ) ≤ l) w810668 (norm_nonneg x) (by positivity))
      (by positivity : (0 : ℝ) ≤ K * Z + 1)
    rw [toBilin'_apply', Real.norm_eq_abs] at w747348
    rw [v027078] at w623347
    rw [e', v027078, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith [le_abs_self (w729349 (w684624 s) ⬝ᵥ w825663 D.L ℝ *ᵥ x)]
  obtain ⟨x, x1, w838305⟩ := w932159 (t := ((K * Z + 1 : ℕ) : ℤ) • w + s) pr h
    (by rw [e]; exact add_mem (V.smul_mem _ w247127) w624511) fun x hx => by
      rw [e, e, add_sub_add_right_eq_sub, Int.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, w187560 x hx, smul_zero]
  · refine ⟨_, x, x1, w838305, by rwa [e, Int.cast_natCast], fun i => (abs_add_le _ _).trans (le_trans (add_le_add ?_ (s2 i))
      (by exact_mod_cast H : (((K * Z + 1) * (Y + 2) ^ c₁ : ℕ) : ℤ) + Z ≤ _))⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul (K * Z + 1)]
    exact mul_le_mul_of_nonneg_left (w850106 i) (Int.natCast_nonneg _)
end w581521.w209888.w417231
