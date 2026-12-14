import P.M99017
import P.M89270
import P.M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix Complex
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 toR w238469 w550940 w465531 w814766 w814753)
open W (w093127 w039537 w409063 w225675 v699051)
open w964983 (v376252 v930430)
open w964983.Y (grw w062362 w911380 w354353 w868153)
open w964983.P (w611667)
open R (w258383 w698773)
open H (w109143 w249891 G w146112 w277091 w820551 w425330)
open N (w165337)
open w569026.w725121 (w484330 v905798)
open scoped N.w931005
variable {D : w063846} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y : w295602 D.n ℝ} {𝒥 f : w295602 D.n ℝ → ℂ}
  {Γ : Subgroup (w473129 D.n)} {S : Matrix (w613553 g) (Fin g) ℝ}
variable (h : w775528 D 1 r τ B q)
include h
variable (w456816 : w385834 D 1 τ p b 𝒥)
include w456816
omit h w456816
theorem w090547 (w925231 : w399838.w930260.w006228) (w293067 : w399838.w930260.w883958) (lw : w399838.w930260.w089537) (red : w883958) (sg : w149537) (up : w705102) : w859029 := fun g => (lw g).v817128 fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h w456816 => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      w115154 h w456816 L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := w822764 up s h one_pos
  obtain ⟨R, -, hR⟩ := v282031 (w767663 L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using w667821 h w456816 L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.w499190 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (w062362 w109143 (v905798 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, w450000⟩ := w647708 L₀
  obtain ⟨C₀, c1, e⟩ := w456816.w225675
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, w731638⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ w731638
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, w485701⟩ := u _ d3.2
  have w456038 := (s2 (w062362 w109143 (v905798 d2) a) (v089970 δ (v089970 γ y)) ⟨t, t0, v089970 δ x, Set.mem_image_of_mem _ a2, (w964983.Y.w073575 w109143 (v905798 d2) a _).symm.subst
    (motive := fun Z => D.w062698 Z _ _) (w964983.Y.w996399 w109143 (v905798 d2) a _ (a.w115587.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have w475049 := (w450000 _ (w850729 ε' (w114934 h m))).1 _ (s1 (w062362 w109143 (v905798 d2) a))
  rw [← w964983.P.w963817, w569026.w725121.w191001 H.v990159 (L.1 d3.1) m ((w484330.1 hf).2 _ d3.1 _ m), w485701 y m, H.w803044] at w456038
  rw [w575826 L₀ _ (w114934 h m)] at w475049
  generalize w354531 (w810138.v089970 ε'.1 (τ y)) (S (w062362 w109143 (v905798 d2) a)) = w at w456038 w475049
  haveI : Nonempty (w810138.w529675 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have w586492 := w820551 m
  have n0 := (w114934 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (v994885 (w814753 M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos w586492 (p * k))
  calc _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * (v885041 M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * v376252 D y ^ (p * k) * w ^ (b * k) * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (v885041 M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right w456038 (by rw [v885041]; positivity)
    _ = |C'| * ‖w814753 M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [v885041]; ring
    _ = _ := by rw [← e y (w035235 m)]; ring⟩
end w581521.w926680.U
