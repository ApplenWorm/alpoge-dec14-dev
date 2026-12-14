import P.M90533
import P.M24127
import P.M68763
import P.M30289

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.w926895
open Matrix w581521.Z.v080436 w581521.w612598 w581521.w612598.Q w581521.w209888.w771673 w581521.w240050.K w465394
open w692049 (v080436 v166931 w277309)
open W (w039537 v413262)
open w209888 (w518530 w460300 w632472)
open w964983 (w731612)
open w964983.P (w902096 w963817 v834731)
open w240050 (v276258)
variable {D : w063846}

theorem w029877 (D : w063846) : ∃ Z : ℕ, ∀ γ ∈ D.w499190 3, Z * w926680.w770535 D D.y₀ (v089970 γ D.y₀ - D.y₀) < 1 → γ = 1 := by
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨C, C0, h⟩ := w964983.P.w963821 (D := D) L.w764984
  obtain ⟨T, hT⟩ := exists_nat_ge (C * ((1 + ‖D.y₀‖) * (1 + (1 + ‖D.y₀‖))))
  have fin : {A : w427199 D.n ℤ | ∀ i, A i ∈ {a : Fin D.n → ℤ | ∀ j, a j ∈ Set.Icc (-T : ℤ) T}}.Finite :=
    .pi' fun _ => .pi' fun _ => Set.finite_Icc _ _
  obtain ⟨c, c0, hc⟩ := ((isCompact_sphere 0 1).union ((fin.image fun A => A.map (Int.cast : ℤ → ℝ) *ᵥ D.y₀ - D.y₀).diff
    (t := {0})).isCompact).exists_forall_le' (f := w926680.w770535 D D.y₀) (a := 0)
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn fun v m =>
      (L.w396750 D.mem).dotProduct_mulVec_pos (m.elim (fun a z => by simp [z] at a) (·.2))
  obtain ⟨Z, w512847⟩ := exists_nat_ge c⁻¹
  refine ⟨Z, fun γ g l => by_contra fun n => l.not_ge (le_trans ?_ (mul_le_mul w512847 (?_ : c ≤ _) c0.le Z.cast_nonneg))⟩
  · exact (inv_mul_cancel₀ c0.ne').ge
  obtain l | l := le_total ‖v089970 γ D.y₀ - D.y₀‖ 1
  · refine hc _ (.inr ⟨⟨γ.1, fun i j => abs_le.1 (Int.cast_le (R := ℝ).1 ?_), rfl⟩, fun z =>
      n (w403989 g (one_mem _) w253539 ((sub_eq_zero.1 z).trans (v834731 _).symm))⟩)
    rw [Int.cast_abs, Int.cast_natCast]
    refine (h γ (v783488.w851393.w206181 g) _ w253539 i j).trans (le_trans ?_ hT)
    have := norm_le_norm_sub_add (v089970 γ D.y₀) D.y₀
    gcongr; linarith
  generalize v089970 γ D.y₀ - D.y₀ = v at l
  have v0 : ‖v‖ ≠ 0 := (one_pos.trans_le l).ne'
  have := hc (‖v‖⁻¹ • v) (.inl (by simp [norm_smul, v0]))
  rw [← smul_inv_smul₀ v0 v, w926680.w770535, mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact this.trans (le_trans (le_mul_of_one_le_left (c0.le.trans this) l) (le_mul_of_one_le_left
    (mul_nonneg (norm_nonneg _) (c0.le.trans this)) l))
theorem v892529 (cn : w731612) (D : w063846) : ∃ Z : ℕ, ∀ Γ N, w209888.w816164 D Γ N → ∃ Ξ : Finset _, Γ.relIndex (D.w499190 3) ≤ Ξ.card ∧ w518530 D Γ Z Ξ := by
  classical
  refine (w029877 D).imp fun Z h Γ N l => ?_
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨Q, _, r, r1, r2, w080042⟩ := w517735 l.1 l.2.2.1 (le_refl (D.w499190 3))
  refine ⟨Finset.univ.image fun q => v089970 (r q) D.y₀, ?_, fun y m => ?_⟩
  · rw [Finset.card_image_of_injective _ fun q q' e => w080042 q q' (by
      rw [w403989 (r1 q) (r1 q') w253539 e, mul_inv_cancel]; exact one_mem _), Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective (fun q => QuotientGroup.mk ⟨_, inv_mem (r1 q)⟩) (QuotientGroup.forall_mk.2 fun γ =>
      (r2 _ (inv_mem γ.2)).imp fun q a => (QuotientGroup.eq.2 a).symm)
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m
  refine ⟨w308752 (r1 q) w253539, fun y' m' γ g o => ?_⟩
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 m'
  have e := h _ (mul_mem (inv_mem (r1 q)) (mul_mem (l.2.2.2 g) (r1 q'))) (lt_of_eq_of_lt (congrArg _
    (((w926680.A.w586945 (w818455 cn (r1 q))).w770535 (a' := D.y₀) (m' := D.mem) _ _).symm.trans (congrArg _ ((mulVec_sub _ _ _).trans
      (congrArg (· - _) ((w963817 _ _ _).symm.trans (by rw [mul_inv_cancel_left, w963817]))))))) o)
  rw [inv_mul_eq_one] at e
  obtain rfl := w080042 q q' (by rwa [e, mul_inv_cancel_right])
  exact ⟨right_eq_mul.1 e, rfl⟩
set_option maxHeartbeats 800000 in
theorem v565840 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (cls : w447711) {p j : ℕ} (E : ℕ) (pp : p.Prime) (c : Nat.Coprime 3 p) {G}
    (g : D.w387038 3 j G) (n : ∃ y ∈ D.X, G y ≠ 0) : ∃ m ≤ E ^ (2 * D.n ^ 2), ∃ f, D.w387038 3 (j * m) f ∧ (∃ y ∈ D.X, f y ≠ 0) ∧
      ∀ a ∈ w056596 D p E 3, ∀ y ∈ D.X, G (w039537 a y) = 0 → f y = 0 := by
  classical
  obtain ⟨ch, -⟩ := w130284 D
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨t, ⟨t1, t2, w823203⟩, w544947⟩ := exists_minimalFor_of_wellFoundedLT _ Finset.card (cls D p E 3 pp c).2
  have un : ∀ a ∈ t, ∀ b ∈ t, ∀ γ ∈ D.w499190 3, a = w277309 γ.1 * b → a = b := fun a u b v γ w e => by_contra fun n =>
    (Finset.card_erase_lt_of_mem u).not_ge (w544947 ⟨Finset.card_erase_le.trans t1, fun _ m => t2 (Finset.mem_of_mem_erase m),
      fun g m => by
        obtain ⟨δ, d, g₀, m₀, rfl⟩ := w823203 g m
        obtain rfl | o := eq_or_ne g₀ a
        · exact ⟨δ * γ, mul_mem d w, b, Finset.mem_erase.2 ⟨Ne.symm n, v⟩, by rw [w418333, mul_assoc, ← e]⟩
        · exact ⟨δ, d, g₀, Finset.mem_erase.2 ⟨o, m₀⟩, rfl⟩⟩ Finset.card_erase_le)
  have w425014 := fun a : t => w011259 (w440266 (t2 a.2))
  have w457948 : ∀ s : Finset t, ∏ a ∈ s, v276258 D (w343542 a.1) j G ∈ w902096 D := fun s =>
    prod_mem fun a _ => w719392 cn L.w764984 L.w926741 ch (w425014 a) g.1
  refine ⟨t.card, t1, ∏ a : t, v276258 D (w343542 a.1) j G, ⟨w457948 _, fun γ w y m => ?_⟩, ?_, fun a' u' y m z => ?_⟩
  · choose δ d π q e using fun a : t => w823203 _ (w261163 (one_mem _) w ((one_mul γ).symm ▸ w) (t2 a.2))
    simp only [show w430843 (1 : w473129 D.n) = 1 from map_one (w622489 _), one_mul] at e
    rw [Finset.prod_apply, Finset.prod_apply, pow_mul, ← Fintype.card_coe, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib]
    refine Fintype.prod_bijective (fun a : t => (⟨π a, q a⟩ : t)) (Finite.injective_iff_bijective.1 fun a b o => Subtype.ext
      (un _ a.2 _ b.2 _ (mul_mem (d a) (inv_mem (d b))) ?_)) _ _ fun a => w453855 cn (w425014 a) (w425014 ⟨_, q a⟩) w (by
        rw [← w555126, ← w555126, ← L.w932100, ← L.w932100]; exact congrArg w343542 (e a)) (g.2 _ (d a)) m
    rw [← mul_one a.1, ← mul_one b.1, ← w658983 γ, ← mul_assoc, ← mul_assoc b.1, e, e, show π a = π b from congrArg Subtype.val o,
      w418333, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (w277309 (δ b)⁻¹.1), w745033, one_mul]
  · have ir := (w924829 D ⊤ D.y₀ ⟨w253539, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩).2.2.2.2.2.2.2.1
    induction (Finset.univ : Finset t) using Finset.induction_on with
    | empty => exact ⟨_, w253539, one_ne_zero⟩
    | insert a s o ih =>
      by_contra! z
      obtain ⟨b, m', n⟩ := n
      obtain ⟨y, m, rfl⟩ := (L.w984431 (w440266 (t2 a.2))).2 m'
      exact (ir _ _ (w719392 cn L.w764984 L.w926741 ch (w425014 a) g.1).1 (w457948 s).1 fun y m =>
        (congrFun (Finset.prod_insert o) y).symm.trans (z y m.1)).elim (fun u => n ((w296431 cn (w425014 a) m).1 (u y ⟨m, L.w889875⟩)))
        fun u => ih.elim fun y v => v.2 (u y ⟨v.1, L.w889875⟩)
  obtain ⟨δ, d, a, u, rfl⟩ := w823203 a' u'
  have := g.2 δ⁻¹ (inv_mem d) (v089970 δ (w039537 a y)) (w308752 d ((t2 u).1.2 y m))
  rw [w528135, w341227] at z
  rw [w234091.w303234, z, mul_zero] at this
  rw [Finset.prod_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, u⟩ : t)) ((w296431 (f := G) (k := j) cn (w425014 ⟨a, u⟩) m).2 this)
theorem v714144 {X : ℝ} {A M E b n : ℕ} (h : 2 ≤ X) (hA : Real.log A ≤ X) (hM : Real.log M ≤ X) (hE : (E : ℝ) ≤ X)
    (l : n ≤ A * M ^ b + A * E ^ b) : Real.log (1 + n) ≤ (b + 2) * X := by
  have e := Real.add_one_le_exp X
  have a1 := Real.le_exp_of_log_le hA
  have a2 := Real.le_exp_of_log_le hM
  have a3 : (E : ℝ) ≤ Real.exp X := by linarith
  have w560602 : (n : ℝ) ≤ Real.exp X * Real.exp X ^ b + Real.exp X * Real.exp X ^ b := (Nat.cast_le.2 l).trans (by push_cast; gcongr)
  have w531508 := one_le_mul_of_one_le_of_one_le (show 1 ≤ Real.exp X by linarith) (one_le_pow₀ (show 1 ≤ Real.exp X by linarith) (n := b))
  rw [Real.log_le_iff_le_exp (by positivity), add_mul, Real.exp_add, Real.exp_nat_mul, two_mul, Real.exp_add]
  nlinarith
def w568150 {R : Type} [CommSemiring R] (c : ℕ) (U : R) : R :=
  U * (4 * U ^ 2 * U + (U * ((4 * U ^ 2) ^ c + 4 * U ^ 2 * (3 * U)) + 4 * U ^ 2 * U)) * U
theorem w006725 {U n k' w₁ w₂ J T r : ℝ} {c : ℕ} (w851666 : 2 ≤ U) (w847787 : 0 < J) (w450000 : 0 ≤ k') (a1 : 0 ≤ w₁) (a2 : 0 ≤ w₂) (w744651 : 0 ≤ T)
    (w575353 : 0 ≤ r) (hn : n ≤ U) (hk : k' ≤ J * (4 * U ^ 2)) (h1 : w₁ ≤ U) (h2 : w₂ ≤ U) (hT : T ≤ U) (hr : r ≤ U) :
    n * (k' * w₂ + (w₁ * (J * (4 * U ^ 2) ^ c + k' * (U + 2 * r)) + k' * U)) * T < J * (⌊w568150 c U⌋₊ + 1) :=
  calc _ ≤ U * (J * (4 * U ^ 2) * U + (U * (J * (4 * U ^ 2) ^ c + J * (4 * U ^ 2) * (U + 2 * U)) + J * (4 * U ^ 2) * U)) * U := by
        gcongr
    _ = J * w568150 c U := by rw [w568150]; ring
    _ < _ := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) w847787

set_option maxHeartbeats 1000000 in
theorem w004989 (cn : w731612) (w130284 : v783488.w832119) (w924829 : F.w311857) (S : w911996) : w519910 S := by
  intro w574703 aux w967231 w902406 pl lp cls w614456 _ D₀ D ι _ cr
  classical
  by_cases al : w851393 (S.C D₀)
  swap
  · exact ⟨0, fun X _ _ _ _ _ x _ _ _ _ _ _ _ _ w322294 => (al ⟨x, (w322294 x (.inl rfl)).1.1, X,
      w869917 (w322294 x (.inl rfl)).1.1 (w322294 x (.inl rfl)).2⟩).elim⟩
  obtain ⟨⟨c₁, w574703⟩, ⟨c₂, aux⟩, ⟨c₃, lp⟩, Z, fb⟩ := And.intro (w574703 D₀ cr al D.n) (And.intro (aux D.n) (And.intro (lp D₀ cr) (v892529 cn D)))
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨w233500, -⟩, -⟩, -⟩ := cr
  obtain ⟨b, hb⟩ : ∃ b, b = 3 * D₀.n ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b + 3 + 1) * (c₁ + c₃ + Z + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := A.w455305 ((4 * .X ^ 2 + .X + (2 * (w568150 c₂ .X + 1) + 1)) ^ c₂)
  obtain ⟨e', w681963⟩ := A.w455305 ((4 * (.X ^ κ) ^ 2 * .X) ^ c₂ * .X ^ (2 * D.n ^ 2))
  simp only [w568150, map_pow, map_add, map_mul, map_one, map_ofNat, Polynomial.aeval_X] at he w681963
  refine ⟨κ * e + e', fun X Γ N M A k x y p v E d s0 w900349 _ pt _ hX cp st _ w085426 w641148 => ?_⟩
  obtain ⟨A', s0, i0, sub⟩ : ∃ A', w460300 Γ M A' D.n X ∧ ι ∈ A' ∧ A ⊆ A' := ⟨_, s0, Finset.mem_insert_self _ _, Finset.subset_insert _ _⟩
  obtain ⟨w563522, w807418, lv, w468464, w234606, w053395, ι', Y₀, w269210, w369714, hA⟩ := id s0
  obtain ⟨⟨w322294, hx⟩, w978985, hy⟩ := And.intro (pt x (.inl rfl)) (pt y (.inr rfl))
  have w659460 : v080436 p (M ^ 3) := ⟨pow_pos lv.1 3, lv.2.1.trans (dvd_pow_self M three_ne_zero), cp.pow_left 3⟩
  have w465394 := w970450 st
  have w012955 : (Module.finrank ℚ k + E : ℝ) ≤ X := (le_add_of_nonneg_right p.cast_nonneg).trans hX
  have w870515 : (E : ℝ) ≤ X := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans w012955
  obtain ⟨-, s₁, n₁, m₁, e₁⟩ := cls D₀ p E _ v.hp.1 w659460.2.2
  obtain ⟨Q, _, r, r1, r2, w080042⟩ := w517735 w659460.1 (le_refl (D₀.w499190 (M ^ 3))) (le_refl (D₀.w499190 3))
  have w430135 : Fintype.card Q ≤ M ^ b := by
    haveI : NeZero (M ^ 3) := ⟨w659460.1.ne'⟩
    refine (Fintype.card_le_of_injective (fun q => (r q).1.map (Int.cast : ℤ → ZMod (M ^ 3))) fun q q' o => w080042 q q'
      ((w257436 (r1 q) (r1 q')).2 (w234091.w014140.2 o))).trans_eq ?_
    exact (show _ = ((M ^ 3) ^ D₀.n) ^ D₀.n from Fintype.card_fun.trans (by simp)).trans (by rw [hb, ← pow_mul, ← pow_mul, sq])
  have w778853 : 1 ≤ X := one_le_two.trans w468464
  have w916375 : ∀ (t : ℝ) (j : ℕ), 0 ≤ t → t ≤ (b + 3 : ℕ) * X + 2 → j ≤ c₁ + c₃ + Z + 1 → t ^ j ≤ X ^ κ := fun t j t0 l l' => by
    rw [hκ, pow_mul]
    exact (pow_le_pow_left₀ t0 (l.trans (by
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right (w058720 w468464 (b + 3)) (zero_le_one.trans w778853)])) j).trans
      (pow_le_pow_right₀ (one_le_pow₀ w778853) l')
  replace w641148 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w778853 (Nat.le_add_right _ e')) d.cast_nonneg).trans_lt w641148
  have UW : X ^ κ ≤ (N + X) ^ κ := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_left N.cast_nonneg) κ
  rw [pow_mul] at w641148
  generalize X ^ κ = U at w641148 w916375 UW
  push_cast at w916375
  have w034423 : 0 ≤ b * X := by positivity
  have w637178 : X ≤ U := (pow_one X).symm.trans_le (w916375 X 1 (by linarith) (by linarith) (by omega))
  have w100349 : (Z : ℝ) ≤ U := le_trans (by exact_mod_cast Z.lt_two_pow_self.le) (w916375 2 Z zero_le_two (by linarith) (by omega))
  have w851666 := w468464.trans w637178
  have UY : U ≤ 4 * U ^ 2 := by nlinarith
  obtain ⟨ρ, w, z, em, w846178, ch, w₁, w₂, lw, pb⟩ := w574703 D ι' Y₀ w563522 w807418 w269210
  have w535036 : ∀ m : ℕ, m ≤ (Y₀ + 2) ^ c₁ → (m : ℝ) ≤ U := fun m l => le_trans (by exact_mod_cast l)
    (w916375 (Y₀ + 2) c₁ (by positivity) (by linarith) (by omega))
  have w560085 := w535036 ρ (le_add_self.trans em.pos.2.2.2.2)
  have w425896 := w535036 w₂ (le_add_self.trans lw)
  replace pb : ∀ α ∈ A', w497977 ((S.C D₀).θ 3) z α w₁ w₂ U := fun α i => by
    obtain ⟨p1, p2, w042049, -, f, w182631, w682313, w734003⟩ := pb _ _ (hA α i).1 (hA α i).2.1 lv.1
    have := Real.log_natCast_nonneg M
    exact ⟨p1, p2, w042049, by linarith, f, w182631, w682313, fun i => w339806 (w734003 i) (w916375 _ _ (by positivity) (by linarith) (by omega))
      fun _ _ => rfl⟩
  obtain ⟨P₀, hP, w593578⟩ : ∃ P₀ : Finset _, (∀ b, b ∈ P₀ ↔ ∃ α ∈ A', ∃ q, w039537 α (v089970 (r q) x) = b) ∧ P₀.card ≤ A'.card * M ^ b :=
    ⟨Finset.image₂ (fun α q => w039537 α (v089970 (r q) x)) A' Finset.univ, fun b => by simp,
      (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ w430135)⟩
  obtain ⟨P₁, hP', w242070⟩ : ∃ P₁ : Finset _, (∀ b, b ∈ P₁ ↔ ∃ α ∈ A', ∃ g ∈ s₁, w039537 α (w039537 g y) = b) ∧ P₁.card ≤ A'.card * E ^ b :=
    ⟨Finset.image₂ (fun α g => w039537 α (w039537 g y)) A' s₁, fun b => Finset.mem_image₂, (Finset.card_image₂_le _ _ _).trans
      (Nat.mul_le_mul_left _ (n₁.trans (Nat.pow_le_pow_right w465394 (by omega))))⟩
  have w844941 : ↑(P₀ ∪ P₁) ⊆ D.X := fun b m => (Finset.mem_union.1 m).elim
    (fun m => let ⟨α, i, q, e⟩ := (hP b).1 m; e ▸ (pb α i).1.2 _ (w308752 (r1 q) w322294.1))
    fun m => let ⟨α, i, _, q, e⟩ := (hP' b).1 m; e ▸ (pb α i).1.2 _ ((m₁ q).1.2 _ w978985.1)
  have w646064 := v714144 w468464 w053395 w234606 w870515 ((Finset.card_union_le _ _).trans (add_le_add w593578 w242070))
  obtain ⟨s, 𝔇, β, h, cs, wr⟩ := ch _ w844941
  have w702372 : 0 ≤ Real.log (1 + (P₀ ∪ P₁).card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
  replace cs := w961937 cs (w916375 _ _ (by positivity) (by linarith) (by omega))
  obtain ⟨sz, hs⟩ := w917843 cs
  have hp : ∀ b ∈ P₀, v413262 (4 * U ^ 2) (s b) := fun b m => by
    have w125775 := w844941 (Finset.mem_union_left _ m)
    obtain ⟨α, i, q, rfl⟩ := (hP b).1 m
    obtain ⟨t, t0, o⟩ := w031811 (w462446 (S.C D₀)) (r1 q) w322294.1
    obtain ⟨n0, u, u0, a⟩ := w869917 w322294.1 hx
    exact w306998 (hs _ w125775 _ ((pl _ _ _ _ _ _ _ _ _ _ (pb α i)).1 _ (w308752 (r1 q) w322294.1) X (by linarith) (w848586 em w125775)
      ⟨o ▸ smul_ne_zero t0 n0, u / t, div_ne_zero u0 t0, fun i => by
        rw [o, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ t0]; exact a i⟩))
      (by nlinarith [mul_le_mul w425896 w637178 (by linarith) (by linarith)])
  obtain ⟨w264715, l', fr⟩ := fb Γ N w900349
  have w277002 := (hP _).2 ⟨ι, i0, (r2 1 (one_mem _)).choose, rfl⟩
  have w630236 : Real.log N ≤ X := (Real.log_le_log (Nat.cast_pos.2 w900349.1) (Nat.cast_le.2 (Nat.le_of_dvd lv.1 ‹_›))).trans w234606
  obtain ⟨K, K0, F, w461042, w012489, w278090, w107538, w517237⟩ := aux D Γ N w _ (4 * U ^ 2) s 𝔇 β h w807418 ⟨⟨ρ, _, z, (w535036 _ le_rfl).trans UY, em, w846178,
    w961937 cs UY⟩, wr, w900349, by linarith, by linarith, w844941, _, Finset.mem_union_left _ w277002, hp _ w277002⟩
    (P₀.filter (· ∈ w632472 S k y x M A)) ((Finset.filter_subset _ _).trans Finset.subset_union_left) w264715 d Z _
    (2 * (⌊w568150 c₂ U⌋₊ + 1) + 1) 0 (fun b m => hp b (Finset.mem_filter.1 m).1)
    (w085426.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ o => ⟨o.1, o.2.1, fun b m => o.2.2 b (Finset.mem_filter.1 m).2⟩)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_trans (by
        have := Nat.floor_le (show 0 ≤ w568150 c₂ U by rw [w568150]; positivity)
        push_cast
        gcongr
        exact this) (he U w851666)) d.cast_nonneg) w641148)
  have w541791 : ∀ α ∈ A', ∀ δ ∈ D₀.w499190 (M ^ 3), ∃ γ ∈ Γ, ∀ u, w039537 α (v089970 δ u) = v089970 γ (w039537 α u) :=
    fun α i δ q => ((w967231 D₀ D _ X Γ M A' w233500 s0 α i).1 δ q).imp fun γ o => ⟨lv.2.2.1 o.1, fun u => by
      rw [← w341227, ← w528135, o.2, w528135, w341227]⟩
  have w411932 : ∀ α ∈ A, ∃ g ∈ s₁, v166931 D F (w039537 α (w039537 g y)) K := fun α i => by
    by_contra! no
    obtain ⟨k', G, w265582, w605166, w327731, w043592, w276529⟩ := w107538 K (s₁.image fun g => w039537 α (w039537 g y)) (fun b m => Finset.mem_union_right _
      ((hP' b).2 ⟨α, sub i, Finset.mem_image.1 m⟩)) fun b m => let ⟨g, a, e⟩ := Finset.mem_image.1 m; e ▸ no g a
    obtain ⟨ψ, h1, h2, h3⟩ := (pl _ _ _ _ _ _ _ _ _ _ (pb α (sub i))).2 _ _ G w605166.1.1 ((w614456 _ _ _ _ _ _ _ _ _ _ z one_pos w327731).1 sz)
    obtain ⟨g, c, -, z0⟩ := lp X _ _ k x y p v E 1 _ ((K + K) * (⌊w568150 c₂ U⌋₊ + 1)) (fun _ => ψ) w659460 w322294 w978985 hy w012955 (by positivity) st
      (fun _ => ⟨h1, h2⟩) (fun γ c t t' g1 g2 cg => by
        obtain ⟨q, a⟩ := r2 γ c
        obtain ⟨γ', c', e1⟩ := w541791 α (sub i) _ a
        have w125775 := w308752 c w322294.1
        refine ⟨0, (h3 _ w125775).2 _ (w276529 _ ((pb α (sub i)).1.2 _ w125775) _ ?_)⟩
        change v166931 D F (w039537 α _) _
        rw [← inv_mul_cancel_right γ (r q), w963817, e1]
        exact ((w902406 D).2.2 Γ lv.2.2.2 _ F w461042 γ' c' _ ((pb α (sub i)).1.2 _ (w308752 (r1 q) w322294.1)) _).2 ((congrArg _ (by ring)).mp
          (w012489 _ (Finset.mem_filter.2 ⟨(hP _).2 ⟨α, sub i, q, rfl⟩, α, i, r q, r1 q, t, t', g1, g2,
            w234091.w917721 (w234091.w587449 w234091.w608540 (w234091.w125699 ((w257436 c (r1 q)).1 a))) cg, rfl⟩)))) (by
        have := w006725 (c := c₂) w851666 (show (0 : ℝ) < K + K by positivity) k'.cast_nonneg w₁.cast_nonneg w₂.cast_nonneg
          (by positivity) ρ.cast_nonneg (w778853.trans w637178) w265582 (w535036 w₁ (le_self_add.trans lw)) w425896
          (w916375 (X + 2) c₃ (by positivity) (by linarith) (by omega)) w560085
        push_cast
        simpa only [mul_one] using this)
    replace z0 := (h3 _ (c.1.2 _ w978985.1)).1 z0
    obtain ⟨δ, c1, g, m, rfl⟩ := e₁ g c
    obtain ⟨γ, c2, e1⟩ := w541791 α (sub i) δ c1
    have := w605166.2 γ⁻¹ (inv_mem c2) _ (w308752 (lv.2.2.2 c2) (w844941 (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, m, rfl⟩))))
    rw [w234091.w303234, ← e1, ← w341227 δ, ← w528135 (w277309 δ.1), show G (w039537 α (w039537 (w277309 δ.1 * g) y)) = 0 from z0, mul_zero] at this
    exact w043592 _ (Finset.mem_image_of_mem _ m) this
  obtain ⟨j, G, w630743, g1, g2, w731638⟩ := w517237 (by_contra fun o => (w278090 w264715 (fun b m => ⟨1, one_mem _, b, m, (v834731 b).symm⟩) l' fr).elim
    fun b a => a.2 (w873567.A.w956631 (f := fun _ => 0) (fun y m => (not_not.1 fun u => o ⟨y, m, u⟩).symm) (Asymptotics.isBigO_zero _ _)))
  obtain ⟨m, m1, f, f1, f2, w207706⟩ := v565840 cn w130284 w924829 cls E v.hp.1 (cp.coprime_dvd_left lv.2.1) g1 g2
  have w314287 : (0 : ℝ) ≤ N := N.cast_nonneg
  refine ⟨_, f, le_trans ?_ ((w681963 _ (by linarith)).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))), f1, f2,
    fun α i => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (w630743.trans (by gcongr; linarith)) ((Nat.cast_le.2 m1).trans (by rw [Nat.cast_pow]; gcongr; linarith))
      m.cast_nonneg (by positivity)
  obtain ⟨g, a, o⟩ := w411932 α i
  obtain ⟨g', a', e1⟩ := (w967231 D₀ D _ X Γ M A' w233500 s0 α (sub i)).2 p E v.hp.1 cp g (m₁ a)
  obtain ⟨t, rfl⟩ := lv.2.1
  refine w207706 g' ⟨a'.1, a'.2.1, w470265.2 ((w470265.1 a'.2.2).imp fun _ ⟨T, u, u'⟩ => ⟨_, nsmul_mem u t, u'.trans (mul_smul _ _ _)⟩)⟩ _
    ((pb α (sub i)).1.2 _ w978985.1) ?_
  rw [← w528135, ← e1, w528135]
  exact w731638 _ (Finset.mem_union_right _ ((hP' _).2 ⟨α, sub i, g, a, rfl⟩)) o

end w581521.w873567.w926895
