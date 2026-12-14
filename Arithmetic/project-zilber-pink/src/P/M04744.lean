import P.M70442
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w314652
open Matrix NumberField Finset
open W (w039537 w748115)
open w209888 (v523025)
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s}
set_option maxHeartbeats 800000 in
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def w648853 {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def w947597 [w399838.T.Sc] [w399838.T.v686540 w063846] (S : w911996) : Prop := ∀ D D' : w063846, w926680.v782114 D → w399838.T.w213904 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.v836415 8) w399838.T.w943200 fun c₁ : ℕ =>
  ∀ w364621 r z, w648853 (fun h : w926680.w926431 S ∧ w926680.v782114 D => h.1 D h.2 c₁) w364621 r z → w399838.T.w213904 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.v836415 8) w399838.T.w943200 fun n : ℕ =>
    ∀ j : ℕ, w399838.T.w213904 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.v836415 8) w399838.T.w943200
      (w236842 fun h : w236842 (fun h : w209888.w811879 ∧ w926680.v782114 D => h.1 D D' h.2) n => h j)
theorem w865264 [w399838.T.Sc] [w399838.T.v686540 w063846] [w094225] : ∀ S, T.w950166 → T.w034446 → T.w541794 → w486235 → T.w790667 → w765474 → T.w518069 → T.w409836 → T.w830746 → T.w749718 → w947597 S := by
  intro S w592866 w491029 w240406 w672876 w091712 set w402042 w969328 w124419 w553883 D D' cr
  have w563522 : W.v699051 D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.w996675.1
  obtain ⟨a₁, w592866⟩ := w592866 D D' w563522
  obtain ⟨a₂, w491029⟩ := w491029 D D'
  obtain ⟨a₃, w402042⟩ := w402042 D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have w410249 := w399838.T.w588642.w309973 hc.le
  obtain ⟨n, w779472, w592866⟩ := w592866 c (by omega) (20 * c ^ 6)
  obtain ⟨w873598, w491029⟩ := w491029 c (by omega)
  obtain ⟨C₃, w402042⟩ := w402042 c (by omega)
  obtain ⟨c₁, b₁, w240406⟩ := w240406 D D' c n
  obtain ⟨b₂, w969328⟩ := w969328 C₃ c c₁
  obtain ⟨b₃, w124419⟩ := w124419 c c₁
  obtain ⟨C', w240406⟩ := w240406 (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, w969328⟩ := w969328 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, w124419⟩ := w124419 (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨w032096, w091712⟩ := w091712 c₁
  have w488362 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 c) (Nat.mul (Nat.pow 1000 1) (w399838.T.v836415 7)) := inferInstance
  have w847355 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 n) (Nat.mul (Nat.pow 1000 2) (w399838.T.v836415 7)) := inferInstance
  have w781874 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 w779472) (Nat.mul (Nat.pow 1000 3) (w399838.T.v836415 7)) := inferInstance
  have w610395 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 w873598) (Nat.mul (Nat.pow 1000 4) (w399838.T.v836415 7)) := inferInstance
  have w428848 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 C₃) (Nat.mul (Nat.pow 1000 5) (w399838.T.v836415 7)) := inferInstance
  have w624779 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 c₁) (Nat.mul (Nat.pow 1000 6) (w399838.T.v836415 7)) := inferInstance
  have w512900 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 b₁) (Nat.mul (Nat.pow 1000 7) (w399838.T.v836415 7)) := inferInstance
  have w778105 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 b₂) (Nat.mul (Nat.pow 1000 8) (w399838.T.v836415 7)) := inferInstance
  have w751262 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 b₃) (Nat.mul (Nat.pow 1000 9) (w399838.T.v836415 7)) := inferInstance
  have w824808 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 C') (Nat.mul (Nat.pow 1000 10) (w399838.T.v836415 7)) := inferInstance
  have w526958 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 k₁) (Nat.mul (Nat.pow 1000 11) (w399838.T.v836415 7)) := inferInstance
  have w930044 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 k₂) (Nat.mul (Nat.pow 1000 12) (w399838.T.v836415 7)) := inferInstance
  have w664785 : w399838.T.w588642 ((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')) (w399838.T.w943200 w032096) (Nat.mul (Nat.pow 1000 13) (w399838.T.v836415 7)) := inferInstance
  refine ⟨c₁, fun w364621 r z w456816 => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have w675911 := w399838.T.w588642.w309973 hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * w364621 + 1 + 1) * w032096 := ⟨_, rfl⟩
  have w891413 := w399838.T.w588642.w309973 h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have w474552 := w399838.T.w588642.w309973 h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (w779472 + (C' + e₄)) * w873598 * 3 := ⟨_, rfl⟩
  have w549363 := w399838.T.w588642.w309973 h₅.le
  obtain ⟨cd, w553883⟩ := w553883 e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((w779472 + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have w506751 := w399838.T.w588642.w309973 h₆.le
  have w952695 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 k) (Nat.mul (Nat.pow 1000 15) (w399838.T.v836415 7)) := inferInstance
  have w792038 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 e₃) (Nat.mul (Nat.pow 1000 16) (w399838.T.v836415 7)) := inferInstance
  have w306799 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 e₄) (Nat.mul (Nat.pow 1000 17) (w399838.T.v836415 7)) := inferInstance
  have w100344 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 e₅) (Nat.mul (Nat.pow 1000 18) (w399838.T.v836415 7)) := inferInstance
  have w192368 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 cd) (Nat.mul (Nat.pow 1000 19) (w399838.T.v836415 7)) := inferInstance
  have w431543 : w399838.T.w588642 ((((w399838.T.w943200 D).v873474 (w399838.T.w943200 D')).v873474 (w399838.T.w943200 w364621)).v873474 (w399838.T.w943200 j)) (w399838.T.w943200 e₆) (Nat.mul (Nat.pow 1000 20) (w399838.T.v836415 7)) := inferInstance
  refine ⟨e₆ + w779472 + w779472 * w873598 + 3, fun y y' U U' t B β e e' ψ P gp ex w807418 w731930 => ?_⟩
  obtain ⟨K, w498638, w456038, w475049, w592866⟩ := w592866 P
  refine ⟨K, w498638, by omega, fun p E x 𝔱 δ pp hP tor w779923 => ?_⟩
  obtain ⟨w635076, w592866⟩ := w592866 y U t E x 𝔱 δ hP tor
  refine ⟨w635076.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' w123008 δ' N w296076 _ w915672 w699727 w797981 ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := w592866 y' U' B β e e' ψ p p' x' w123008 δ' N gp ex w807418 w731930 pp w296076 w915672 w779923 w699727 w797981 ir hN
  have w314287 : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have w926680 : 2 ≤ W := by omega
  rcases w491029 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((v049081 hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := w240406 _ q s τ₀ w456038
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have w768082 : τ.N ≤ N := Nat.le_of_dvd w314287 (w666935 _ _ fun l m => (τ.pl l m).2.2.1)
  have w744651 : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 w314287.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have w780697 : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ w744651).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases w641148 : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ v049081 (h.trans (v049081 (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) w641148)) _)) 3
    have h2 := (w553883 (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (v049081 (w379915 w926680 (hq₁.trans (v049081 (w379915 w926680 hq
      (w926680.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (w553883 N w314287).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 w314287.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (w133489 w926680 _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace w641148 := not_le.1 w641148
  obtain ⟨lv, w069117, R, R', r1, r2, w080042, w773159, w126696, w884570⟩ := w672876 _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := w969328 _ _ _ _ s τ q₁ κ
  obtain ⟨w648101, w902116⟩ := w464261 κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have w654583 : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.w910061.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (w641148.le.trans w768082)) (Nat.pow_le_pow_left w768082 2))
  have w910061 := κ.b.w910061.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := w456816 κ.D₁ (w622489 ℚ κ.b.ι) (q₁ + 3) 3 κ.b.w910061.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := w910061.1; ⟨a, a0, by omega, a2⟩,
    w910061.2.1, w910061.2.2.1, w910061.2.2.2.1, w910061.2.2.2.2.1.trans (by push_cast; omega), w910061.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have w590009 : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have w553964 : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    w785731 (le_trans (by omega) (Nat.le_mul_of_pos_right _ w744651)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.v159054 R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.w451517.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, w069117 a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (w553964 _ (w654583.trans ((Nat.pow_le_pow_right w314287 (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (w553964 _ (w080042.trans (Nat.mul_le_mul_left 2 ((v049081 w654583 _).trans (Nat.pow_le_pow_right w314287 (by omega)))))), g1 R r2 w773159,
    κ.num.2.2.2.1, w654583.trans (Nat.pow_le_pow_right w314287 (by omega)), by omega, Nat.lt_succ_self _, w892461
      (w091712 _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.w080424.1 _ (w910061.2.2.2.1 x s.w022064.1.pt.1.1) κ.w080424.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    w124419 _ _ _ _ s τ q₁ κ w475049 E _ _ R R' r1 w126696 ((up (by omega) (by omega)).trans_lt w641148) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' w460362 h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.w932100 _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have w345149 : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact v049081 (w379915      w345149 (v049081 (w379915 w345149 (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (w133489 w345149 5)) w364621)
      (le_trans (by omega) (pow_one u).ge)) w032096
  · rw [w884570]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ w641148.le).trans w902116)) (pow_pos κ.b.w910061.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (w579685 (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ w460362 fun l m ϱ li => w402042 _ q s τ l m G ρ ρ' ϱ ⟨w460362, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end w581521.w608183.w314652
