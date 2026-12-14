import P.M45429
import P.M89270
import P.M72816
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w449706
open Matrix w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026.w708367 Submodule
open w240050.w620167 (w823596 w347119 v959090 w287158)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 w056596)
open N.A (w553413 w111766 w857025)
open N.w931005 (w374330 v401834 w128473)
open NormedSpace (exp)
open scoped N.w931005
section
variable {n W : ℕ} {D H : w063846} {l : w427199 D.n ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {ψ : Matrix (Fin H.n) (Fin D.n) ℚ} {c : w295602 D.n ℝ} {q : ℚ}
  {y : w295602 H.n ℝ} {γ : w473129 D.n} {γ' : w473129 H.n}
namespace w670450
variable (I : w670450 n W D H l φ ψ c q)
include I
end w670450
theorem w341605 (w : w349292) (z : w017897) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 12) w399838.w930260.w943200 fun k => ∀ W D H l φ ψ c q, w670450 n W D H l φ ψ c q → ∀ y ∈ H.X,
    (w467740 H W y → w467740 D (W ^ k) (w343542 φ *ᵥ y + c)) ∧ (w467740 D W (w343542 φ *ᵥ y + c) → w467740 H (W ^ k) y) := by
  obtain ⟨c1, a⟩ := w896005 w z n
  obtain ⟨c2, b⟩ := w845391 w z n
  refine ⟨(c1 + 3) * c2, fun W D H l φ ψ c q I y m => ⟨fun s => ?_, fun s => ?_⟩⟩ <;> rw [pow_mul]
  · obtain ⟨S, s1, s2, w624511⟩ := a H W y (w277309 1) I.o' s (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans I.o.2.2.2))
      ((w411693 1 y).symm.trans ((congrArg (· *ᵥ y) w533388).trans (one_mulVec y)))
    obtain ⟨S', t1, t2, w823203⟩ := I.w293049 (k := c1 + 2) m (s1.trans (w086630 (w487574 I.o.v224196 (by omega)))) w624511
    exact b D _ _ S' (I.o.mono (Nat.le_self_pow (by omega) W)) (I.L.v509008 m).1 t1 (w823203 fun a p => (s2 a p).2) t2
  obtain ⟨S, s1, s2, w624511⟩ := a D W _ l I.o s I.L.i I.dl (I.L.v509008 m).2
  obtain ⟨k, w450000, e⟩ := I.L.w807418 I.dp I.w187560 m
  refine b H _ y ((k • (w343542 ψ).mulVecLin) '' S) (I.o'.mono (Nat.le_self_pow (by omega) W)) m (Set.image_subset_iff.2 fun v p => by
    rw [Nat.cast_pow, pow_add, mul_comm]; exact e _ v (s1 p)) ?_ ((smul_mem_iff _ w450000).1 ?_)
  · rintro _ ⟨u, p, rfl⟩ _ ⟨v, r, rfl⟩
    change ⁅k • w343542 ψ *ᵥ u, k • w343542 ψ *ᵥ v⁆ = 0
    rw [smul_lie, lie_smul, ← I.L.w182488 (s2 u p).1, (s2 u p).2 v r, mulVec_zero, smul_zero, smul_zero]
  simpa only [LinearMap.smul_apply, mulVecLin_apply, mulVec_add, I.L.v385814, I.L.w544219, add_zero] using
    apply_mem_span_image_of_mem_span (k • (w343542 ψ).mulVecLin) w624511
end
variable {D H : w063846} {n W : ℕ} {T r : ℝ}
theorem w618390 (h : w325972) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 33) w399838.w930260.w943200 fun k => ∀ W D l y, v364617 n W D → D.v463352 D l → w921278 W l → y ∈ w409063 D (w093127 l) →
    ∃ x ∈ w409063 D (w093127 l), w739545 D (W ^ (k + 1)) x := let (.intro (b := _) c h) := h n
  ⟨3 * c, fun W D l y o i d m => (h D W o.1 o.2.1 o.2.2.1 W l y i d m).imp fun _ a => ⟨a.1, w526998 a.2.1
    ((w596892 o.2.2.2 le_rfl le_rfl c).trans (Nat.pow_le_pow_right (by have := o.2.2.2; omega) (Nat.le_succ _)))⟩⟩
theorem w134297 (h : w325972) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 34) w399838.w930260.w943200 fun k => ∀ W D, v364617 n W D → ∃ x, w739545 D (W ^ (k + 1)) x := (w618390 h n).v817128 fun _ h W D o =>
  (h W D (w277309 1) _ o (w287438 (M := 3) (one_mem _)).1 (w278755 (w328507 _) (one_le_two.trans o.2.2.2))
    ⟨w347119, by rw [w280287, w533388, one_mulVec]⟩).imp fun _ a => a.2
theorem w727742 (w : w349292) (h : w325972) (z : w537372) (n : ℕ) : w399838.w930260.w213904 (w399838.w930260.w943200 n) (w399838.w930260.v836415 35) w399838.w930260.w943200 fun k => ∀ W D H l φ ψ c q Γ, w670450 n W D H l φ ψ c q → w816164 D Γ W →
    ∃ Γ', w816164 H Γ' (W ^ k) ∧ ∀ γ', γ' ∈ Γ' ↔ ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ := by
  obtain ⟨c0, s⟩ := w869685 w n
  obtain ⟨c1, h⟩ := w134297 h n
  obtain ⟨c2, z⟩ := z n
  obtain ⟨w915672, w⟩ := w n
  obtain ⟨b, w602661, w747348, w583709⟩ : ∃ b, w399838.w930260.w588642 (w399838.w930260.w943200 (max ((c0 + 1 + 1) * n) (3 * w915672 + (1 + (n * 3 + 7))))) (w399838.w930260.w943200 b) 0 ∧
    (c0 + 1 + 1) * n ≤ b + 1 ∧ 3 * w915672 + (1 + (n * 3 + 7)) ≤ b := ⟨_, .w309973 le_rfl, (le_max_left _ _).trans (Nat.le_succ _), le_max_right _ _⟩
  refine ⟨(c1 + 1) * ((b + 3) * c2), fun W D H l φ ψ c q Γ I v => ?_⟩
  obtain ⟨y, w456816⟩ := h W H I.o'
  have w247127 := Nat.le_self_pow c1.succ_ne_zero W
  replace I := I.mono w247127
  replace v : w816164 D Γ _ := ⟨v.1, v.2.1, v.2.2.trans w247127⟩
  rw [pow_mul]
  generalize W ^ (c1 + 1) = W at I v w456816
  have t := I.o.v224196
  replace w247127 := Nat.le_self_pow b.succ_ne_zero W
  let Γ' : Subgroup (w473129 H.n) :=
    { carrier := {γ' | ∃ γ ∈ Γ, w277309 γ * φ = φ * w277309 γ' ∧ w277309 γ * l = l * w277309 γ}
      mul_mem' := fun ⟨_, a, e, f⟩ ⟨_, a', e', f'⟩ => ⟨_, mul_mem a a', w304916 e e', w304916 f f'⟩
      one_mem' := ⟨1, one_mem _, by simp [w277309], by simp [w277309]⟩
      inv_mem' := fun ⟨_, a, e, f⟩ => ⟨_, inv_mem a, w062832 e, w062832 f⟩ }
  have t1 : ∀ δ : H.w499190 3, w739545 H W (w343542 (w277309 δ.1⁻¹) *ᵥ y) := fun δ => by
    simpa using! w561233 (N := 1) (w287438 (inv_mem δ.2)).1 (inv_eq_right_inv (w745033 δ.1).2 ▸ w328507 _) w456816
  obtain ⟨S, s1, s2⟩ := z D W I.o.1 I.o.2.1 I.o.2.2.1 Γ W (W ^ (b + 1)) v
  choose γ g1 p g2 w731638 _ w969539 using fun δ : H.w499190 3 => s2 l _ I.L.i (w278755 I.dl w247127) (I.L.v509008 (t1 δ).1).2 (by
    obtain ⟨P, B⟩ := s H W _ I.o' (t1 δ)
    obtain ⟨S', u1, w780697, -⟩ := I.w293049 (t1 δ).1 subset_rfl (w620905 B trivial)
    exact w717044 I.o.1 (I.o.mono (Nat.le_self_pow (Nat.succ_ne_zero _) W)).v224196 (I.L.v509008 (t1 δ).1).1 (span_mono u1 w780697) (by
      exact_mod_cast (pow_mul _ _ _).ge.trans (w487574 t w747348)))
  have j : Function.Injective fun a : H.w499190 3 ⧸ Γ'.subgroupOf (H.w499190 3) => (⟨_, g2 a.out⟩ : S) := fun a a' e => by
    rw [← a.out_eq, ← a'.out_eq]
    replace e : p a.out = p a'.out := congrArg Subtype.val e
    generalize a.out = δ, a'.out = δ' at e
    have m := mul_mem (inv_mem (g1 δ')) (g1 δ)
    have e0 : w277309 ((γ δ')⁻¹ * γ δ) = w277309 (γ δ')⁻¹ * w277309 (γ δ) := w283727 _ _
    have e1 : w277309 ((γ δ')⁻¹ * γ δ) * l = l * w277309 ((γ δ')⁻¹ * γ δ) := by
      rw [e0, mul_assoc, ← w731638, e, ← mul_one (p δ').1, ← (w745033 (γ δ')).1, ← mul_assoc (p δ').1, w731638, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        (w745033 _).2, one_mul, mul_assoc]
    obtain ⟨γ', m', e2⟩ := I.v163401 (v.1 m) e1
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (Set.mem_of_eq_of_mem (eq_inv_of_mul_eq_one_right (a := γ') (by_contra fun d => ?_))
      (Γ'.inv_mem ⟨_, m, e2, e1⟩)))
    have k := ((w H W I.o'.1 I.o'.2.1 I.o'.2.2.1 3 W _ (t1 δ')).2 _ (mul_mem m' (δ⁻¹ * δ').2) d dvd_rfl).1
    have w858269 : (1 : ℝ) < W ^ (b + 1) := one_lt_pow₀ (by linarith) b.succ_ne_zero
    have w475049 := w237190 I.o.1 t ((w314604 (v.1 (g1 δ))).2 _ (I.L.v509008 (t1 δ).1).1) ((w314604 (v.1 (g1 δ'))).2 _ (I.L.v509008 (t1 δ').1).1)
      (e ▸ w969539 δ) (w969539 δ') (by rw [Nat.cast_pow]; exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).2 w858269.le))
    rw [← mul_inv_cancel_left (γ δ') (γ δ), w283727, ← mulVec_mulVec, ← mulVec_sub, w187285 (w314604 (v.1 (g1 δ'))).1, ← w280287,
      show w093127 _ *ᵥ (_ + c) = _ from (mulVec_add _ _ _).trans (congrArg₂ _ (w365676 e2 _) (I.w828527 (v.1 m) e1)), add_sub_add_right_eq_sub,
      ← mulVec_sub, I.L.v385319, I.L.v385814, Nat.cast_pow, one_div, inv_pow, le_mul_inv_iff₀ (by positivity)] at w475049
    rw [v974390, w564210, w411693, mulVec_mulVec, ← w932100, show w277309 _ * w277309 δ'.1⁻¹ = w277309 γ' * w277309 δ.1⁻¹ from (w283727 _ _).symm.trans
      ((congrArg _ (by simp [mul_assoc])).trans (w283727 _ _)), w932100, ← mulVec_mulVec] at k
    have z0 := (w130284 (t1 δ').1).w374192 (w343542 (w277309 γ') *ᵥ w343542 (w277309 δ.1⁻¹) *ᵥ y - w343542 (w277309 δ'.1⁻¹) *ᵥ y)
    generalize 𝐐[H, _] _ _ = A at k w475049 z0
    have w303567 : A * (W ^ (b + 1)) ^ 2 ≤ W ^ (1 + (n * 3 + 7)) := (le_mul_of_one_le_left (by positivity) (by exact_mod_cast I.w187560 : (1 : ℝ) ≤ W * q)).trans
      ((by ring : _ = W ^ 1 * (q * A * _)).trans_le (pow_add (W : ℝ) 1 _ ▸ mul_le_mul_of_nonneg_left w475049 (by positivity)))
    have := (w052607 t (by exact_mod_cast w596892 I.o.2.2.2 le_rfl le_rfl w915672 : (W + W + 2 : ℝ) ^ w915672 ≤ _) w303567 (by positivity)).trans
      (w487574 (j := b + 1) t (w583709.trans b.le_succ))
    have w824431 := mul_le_mul_of_nonneg_right k (sq_nonneg ((W : ℝ) ^ (b + 1)))
    rw [mul_assoc] at w824431
    exact (w824431.trans this).not_gt (by nlinarith)
  have := Finite.of_injective _ j
  exact ⟨Γ', ⟨fun _ ⟨_, a, e, f⟩ => let ⟨_, m, e'⟩ := I.v163401 (v.1 a) f
    Units.ext (w342742 (v745273 (v857391.1 I.L.S.hom.2.1) (e'.symm.trans e))) ▸ m, Nat.card_pos, (Nat.card_le_card_of_injective _ j).trans
    ((Nat.card_eq_finsetCard S).trans_le (s1.trans (w988202 I.o.2.2.2 w247127 w247127 le_rfl c2)))⟩, fun _ => .rfl⟩
end w581521.w569026.w449706
