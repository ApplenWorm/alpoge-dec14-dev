import P.M67839
import P.M23189

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874 w581521.v405338
open w810138 (w478944)
open w581521.w964983 (v930430)

variable {D D' : w063846} {ι ι' : Type} {Γ : Subgroup (w473129 D.n)} {Γ' : Subgroup (w473129 D'.n)} {u : w295602 D.n ℝ → ι → ℂ} {u' : w295602 D'.n ℝ → ι' → ℂ} {k : ℕ}
theorem w644741 (c : w963519 D Γ k u) (r : ℕ) : w963519 D Γ (k + r * k) fun y (p : ι × ι) => u y p.1 * u y p.2 ^ r := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ w457948 D from (c.w457948 p.1).1) (pow_mem (c.w457948 p.2).1 r), w730606 (c.w457948 p.1).2 (w540123 (c.w457948 p.2).2 r)⟩,
    fun y m z => (Function.ne_iff.1 (c.ne y m)).elim fun i a => mul_ne_zero a (pow_ne_zero r a) (congrFun z (i, i)),
    fun x m y m' ⟨s, _, e⟩ => c.sep x m y m' (w096910 (c.ne x m) (c.ne y m') fun i j => ?_)⟩
  obtain ⟨l, a⟩ := Function.ne_iff.1 (c.ne y m')
  have o : ∀ i, u y i * u y l ^ r = s * (u x i * u x l ^ r) := fun i => congrFun e (i, l)
  exact mul_right_cancel₀ (pow_ne_zero r a) (by linear_combination u x i * o j - u x j * o i)
theorem w620025 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : ∃ k, w963519 D (D.w499190 3) (k + 1) θ := by
  obtain ⟨k, w450000, f⟩ := B.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 w450000
  exact ⟨k, fun i => ⟨B.w499379 i, mul_one (k + 1) ▸ ((f 1 fun y => θ y i).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, by simp⟩).2⟩, B.model.ne,
    fun x m y m' p => ((B.sep x m y m').1 p).imp fun _ t => ⟨t.1, x, rfl, t.2⟩⟩
variable (v : w579524)
include v
theorem w968471 {E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) {Δ} (g : w478217 e Γ Γ' Δ) (c : w963519 D Γ k u) (c' : w963519 D' Γ' k u') :
    w963519 E Δ k (w228768 e u u') := by
  refine ⟨fun p => ⟨mul_mem (show _ ∈ w457948 E from w397338 h v.ch (c.w457948 p.1).1) (w971959 h v.ch (c'.w457948 p.2).1),
    fun γ m z a => ?_⟩, fun z a o => ?_, fun z a z' a' ⟨s, s0, o⟩ => ?_⟩ <;> obtain ⟨x, y, rfl⟩ := w133794 e z <;>
    obtain ⟨a, b⟩ := (w719340 h x y).1 a
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    simp only [w055416, w771944, v930430, w957479, w649772 h v.ch a b]
    exact (congrArg₂ _ ((c.w457948 p.1).2 α i x a) ((c'.w457948 p.2).2 β j y b)).trans (by rw [mul_pow, mul_mul_mul_comm]; rfl)
  · obtain ⟨i, p⟩ := Function.ne_iff.1 (c.ne x a)
    obtain ⟨j, q⟩ := Function.ne_iff.1 (c'.ne y b)
    exact mul_ne_zero p q ((w771944 u u' (i, j)).symm.trans (congrFun o _))
  · obtain ⟨x', y', rfl⟩ := w133794 e z'
    obtain ⟨a', b'⟩ := (w719340 h x' y').1 a'
    have o : ∀ i j, u x' i * u' y' j = s * (u x i * u' y j) := fun i j => by
      simpa only [w771944, Pi.smul_apply, smul_eq_mul] using congrFun o (i, j)
    obtain ⟨i₀, p⟩ := Function.ne_iff.1 (c.ne x' a')
    obtain ⟨j₀, q⟩ := Function.ne_iff.1 (c'.ne y' b')
    obtain ⟨α, i, _, rfl, rfl⟩ := c.sep x a x' a' (w096910 (c.ne x a) (c.ne x' a') fun i j => mul_right_cancel₀ q (by
      linear_combination u x i * o j j₀ - u x j * o i j₀))
    obtain ⟨β, j, _, rfl, rfl⟩ := c'.sep y b y' b' (w096910 (c'.ne y b) (c'.ne y' b') fun i j => mul_right_cancel₀ p (by
      linear_combination u' y i * o i₀ j - u' y j * o i₀ i))
    exact ⟨_, (g _).2 ⟨α, i, β, j, rfl⟩, _, rfl, (w055416 _ _ _ _).symm⟩
theorem den (w341874 : w447751) {E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : w028215 e) (Y : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ φ, D.Hom D' φ →
    ∀ γ ∈ E.w499190 3, w591806 (E.v804134 (v089970 γ (w426023 e x (w343542 φ *ᵥ x)))) Y → ∀ a, w684624 a ∈ D.v804134 x → ∃ b, (N : ℚ) • φ *ᵥ w684624 a = w684624 b := by
  obtain ⟨l, w341874⟩ := w341874 D D' E e h
  refine ⟨((Y + 2) ^ l).factorial, Nat.factorial_pos _, fun x i φ p γ o t a w => ?_⟩
  have z := (w719340 h _ _).2 ⟨i, p.2 x i⟩
  rw [w270377 v (w648609 v.lv (v905798 v.lv o)) (y := w426023 e x (w343542 φ *ᵥ x)) z] at t
  obtain ⟨α, -, β, -, rfl⟩ := (w533209 h v γ).1 o
  have w456038 : E.v804134 (w426023 e x (w343542 φ *ᵥ x)) ≤ LinearMap.range ((w900012 ℚ e).comp (LinearMap.id.prod φ.mulVecLin)) := w731507 ⟨z, by
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩
    exact ⟨_, (congrArg (w426023 e _) ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a') (p.1 a)).trans (mulVec_mulVec _ _ _).symm))).trans
      (w936440 h _ _ _ _).symm⟩, L.w990276.2 fun ψ => ⟨_, (congrArg (w426023 e _) (L.w717446 ψ φ x).symm).trans (w308360 ψ).symm⟩⟩
  have w475049 : ∀ a b, w430843 (v908891 e α β) *ᵥ w426023 e a b = w426023 e (w430843 α *ᵥ a) (w430843 β *ᵥ b) := fun a b => by rw [w430843, w957479, w150287]; rfl
  have w303567 : ∀ {n} (γ : w473129 n) a, w430843 γ⁻¹ *ᵥ w430843 γ *ᵥ a = a := fun γ a =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (L.w619373 γ).2).trans (one_mulVec a))
  have w824431 : ∀ b, v780494 e 0 b ∈ (E.v804134 (w426023 e x (w343542 φ *ᵥ x))).map (w430843 (v908891 e α β)).mulVecLin → b = 0 := fun b ⟨w, w247127, w187560⟩ => by
    obtain ⟨a, rfl⟩ := w456038 w247127
    obtain ⟨w223984, y2⟩ := (w584070 _ _ _ _).1 ((w475049 a (φ *ᵥ a)).symm.trans w187560)
    rw [← y2, ← w303567 α a, w223984, mulVec_zero, mulVec_zero, mulVec_zero]
  obtain ⟨N, n0, n1, w570428⟩ := w341874 _ _ t fun b w _ => w824431 b w
  obtain ⟨y, w223984⟩ := w079738.1 (w731507 (w546915 h (L.w958473 z)) w)
  obtain ⟨a', y2⟩ := w456038 w223984
  obtain ⟨rfl, rfl⟩ : a' = w684624 a ∧ φ *ᵥ a' = y := (w584070 _ _ _ _).1 y2
  obtain ⟨f, w501625⟩ := w570428 (α.1 *ᵥ a) (w430843 β *ᵥ φ *ᵥ w684624 a) ⟨_, w223984, (w475049 _ _).trans (congrArg (w426023 e · _) (v286093.w680328 _ a).symm)⟩
    fun b w => by simp [w824431 b w, v027078]
  obtain ⟨c, r⟩ := Nat.dvd_factorial n0 n1
  refine ⟨(c : ℤ) • β⁻¹.1 *ᵥ f, ?_⟩
  rw [r, Nat.cast_mul, mul_comm, mul_smul, ← w303567 β (φ *ᵥ _), ← mulVec_smul, w501625]
  exact (congrArg _ (v286093.w680328 _ f).symm).trans (funext fun _ => by simp [w684624])
theorem w502884 (hk : w678707) (pc : w516496) (w962180 : w876214) (ms : w167898) (w341874 : w447751) {S : w911996} (w040329 : w650551 S) : w836032 S := fun D y m s L' J j => by
  classical
  obtain ⟨E, e, h⟩ := v592540 D ⟨_, L', J, j⟩
  have B' := ((S.C ⟨_, L', J, j⟩).base 3 three_pos dvd_rfl).1
  obtain ⟨k, c⟩ := w620025 ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨k', c'⟩ := w620025 B'
  obtain ⟨T, t1, t2⟩ := v302180 ((v.w899098 ⟨_, L', J, j⟩).1 3 three_pos).2
  obtain ⟨r, ga⟩ := w670872 v w962180 (w365333 v.lv ((v.w899098 E).1 3 three_pos)) (w968471 v h (w533209 h v) (w644741 c k')
    ((show k' + 1 + k * (k' + 1) = k + 1 + k' * (k + 1) by ring) ▸ w644741 c' k)) ms w040329
      (insert ((S.C D).ζ 3) (insert ((S.C ⟨_, L', J, j⟩).ζ 3) s))
  refine (den v w341874 h ((T.card + 2) ^ r)).imp fun N o => ⟨o.1, fun d A A' α d0 i a a' f => ?_⟩
  have z : w343542 α *ᵥ y ∈ w063846.X ⟨_, L', J, j⟩ := i.2.2.2 y m
  obtain ⟨γ, g, t⟩ := ga _ _ ((w719340 h _ _).2 ⟨m, z⟩) ⟨T.image fun t p => (S.C D).θ 3 y p.1.1 * (S.C D).θ 3 y p.1.2 ^ k' *
    ((S.C ⟨_, L', J, j⟩).θ 3 (v089970 t (w343542 α *ᵥ y)) p.2.1 * (S.C ⟨_, L', J, j⟩).θ 3 (v089970 t (w343542 α *ᵥ y)) p.2.2 ^ k), Finset.card_image_le,
    fun σ fx => by
    obtain ⟨u, u1, w780697⟩ := f σ fun z w => fx z (by simp [w])
    obtain ⟨x1, w838305⟩ := (S.C ⟨_, L', J, j⟩).ex 3 σ three_pos dvd_rfl (fx _ (by simp))
    obtain ⟨_, w, w247127, w187560⟩ := x1 _ z
    obtain ⟨β, w747348, w583709, rfl, -⟩ := hk D ⟨_, L', J, j⟩ (w964141 (S.C D)) (w964141 (S.C ⟨_, L', J, j⟩)) σ α y y _ u w (pc _ _ _ _) i u1 w247127
    obtain ⟨w', w850106, w392929⟩ := (S.C ⟨_, L', J, j⟩).inv _ _ _ _ w247127
    obtain ⟨-, -, w991243, w144888, -⟩ := (S.C D).wf _ _ _ _ u1
    have w364621 : w966720 w := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ w247127).2.2.2.1
    have w817562 : w966720 w' := ((S.C ⟨_, L', J, j⟩).wf _ _ _ _ w850106).2.2.2.1
    have w542239 : ∀ {α : w427199 D.n ℚ}, D.v463352 ⟨_, L', J, j⟩ α → IsUnit α.det := fun i => w841299 i.1
    rw [w394899 w144888 w364621] at w583709
    have cc := (((w966720.const A).mul w144888).mul (.const A')).mul w817562
    have q : v080706 (fun N => A * u N * A' * w' N) = w693447 (((d ^ 2 : ℕ) : ℚ) • (α * β⁻¹)) := by
      have : v080706 u = w693447 β⁻¹ * (v080706 w * w693447 α) := by rw [w583709, ← mul_assoc, ← w700150, nonsing_inv_mul _ (w542239 w747348), w035830, one_mul]
      rw [w001372, w001372, w001372, w302944, w302944, w277309, w277309, a, a', this]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      rw [← mul_assoc (w693447 α) (w693447 α⁻¹), ← w700150, mul_nonsing_inv _ (w542239 i), w035830, one_mul, ← w001372,
        w254000 fun N p => w641549 (w392929 N p), w762015, mul_one, w700150, Nat.cast_pow, sq]
    obtain ⟨Z, w617143⟩ := w490111 cc q
    choose G w020316 using w917721 (w125699 ((w545402 cc (.const Z)).2 (q.trans (w617143 ▸ (w302944 Z).symm)) _ (pow_pos d0 2))) (w587449 w780697 w608540)
    have w209388 : w277309 (of G) = α * β⁻¹ := (v745273 (pow_pos d0 2)).1 (w617143 ▸ Matrix.ext fun i l => by
      simpa using congrArg (Int.cast : ℤ → ℚ) (w020316 i l).symm)
    have w574720 : w343542 (w277309 (of G)) *ᵥ w343542 β *ᵥ y = w343542 α *ᵥ y := by
      rw [mulVec_mulVec, ← w932100, w209388, nonsing_inv_mul_cancel_right _ _ (w542239 w747348)]
    obtain ⟨γ, g1, g2⟩ := (w476878 v.lv ⟨_, L', J, j⟩).1 (of G) (show w509195 L' (w277309 (of G)) from w209388 ▸ ⟨((isUnit_iff_isUnit_det _).2 (w542239 i)).mul
      (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (w542239 w747348))), fun x => by
        have := w747348.2.2.1 (β⁻¹ *ᵥ x)
        rw [mulVec_mulVec, mul_nonsing_inv _ (w542239 w747348), one_mulVec] at this
        rw [← mulVec_mulVec, ← mul_assoc, ← i.2.2.1, mul_assoc, mul_assoc, ← mul_nonsing_inv_cancel_right β (ad L' ℚ x) (w542239 w747348), ← this,
          mul_assoc β, nonsing_inv_mul_cancel_left _ _ (w542239 w747348)]⟩) _ (w747348.2.2.2 y m) (w574720.symm ▸ z)
    obtain ⟨t, w223984, δ, y2, w501625⟩ := t2 _ (inv_mem g1)
    obtain ⟨s, s0, s1⟩ := ((((S.C D).ex 3 σ three_pos dvd_rfl (fx _ (by simp))).2 _ _ _ u1 w991243)).2.2
    obtain ⟨s', s2, w624511⟩ := w864450 (w838305 _ _ _ w247127 w187560).2.2 (w203803 ((B'.sep _ (w893910 v.lv (t1 t w223984) z) _ (w747348.2.2.2 y m)).2 ⟨δ, y2, by
      rw [← w963817, ← w501625]
      exact (v568754.w303234 γ _).symm.trans (congrArg _ ((congrFun (v286093.w555126 γ) _).symm.trans (by rw [w430843, g2]; exact w574720)))⟩))
    refine ⟨_, Finset.mem_image_of_mem _ w223984, s * s ^ k' * (s' * s' ^ k), by simp [s0, s2], funext fun p => ?_⟩
    have w886459 : ∀ i, (S.C D).θ 3 y i = s * σ ((S.C D).θ 3 y i) := congrFun s1
    have w407511 : ∀ i, (S.C ⟨_, L', J, j⟩).θ 3 (v089970 t (w343542 α *ᵥ y)) i = s' * σ ((S.C ⟨_, L', J, j⟩).θ 3 (w343542 α *ᵥ y) i) := congrFun w624511
    simp only [w771944, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, w407511]
    conv_lhs => rw [w886459 p.1.1, w886459 p.1.2]
    ring⟩
  exact o.2 y m α i.2.2 γ g t

end w581521.w355979
