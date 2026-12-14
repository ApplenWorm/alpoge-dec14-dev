import P.M35198
import P.M89270
import P.M99543
import P.M97688
import P.M21195
import P.M41652
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
local instance (priority := 500) w399838.w930260.w236191 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.e2 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.e2 (n w187536)) w324884 := w689790
local instance (priority := 500) w399838.w930260.w301580 {Sₜ w324884} {w110917 : Type} {w973708 : w110917 → ℝ} {n : w110917 → ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => delta% w581521.w926680.U.w221971 (n w187536)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w369169 w973708 fun w187536 => w581521.w926680.U.w221971 (n w187536)) w324884 := w689790
local instance w399838.w930260.w121171 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.e2 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.e2 n)) w324884 := w689790
local instance w399838.w930260.w665701 {Sₜ w324884} {n : ℕ} [w689790 : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (delta% w581521.w926680.U.w221971 n)) w324884] : w399838.w930260.w488775 Sₜ (w399838.w930260.w943200 (w581521.w926680.U.w221971 n)) w324884 := w689790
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
theorem w083241 (w924829 : F.w311857) (sp : w234091.w792789) (w : w349292) (h : w325972) {D₀ H₀ : w063846} {t₀ φ₀ w652736 c₀ q} (Y : w915273 D₀ H₀ t₀ φ₀ w652736 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : v699051 D₀) (n : ℕ) : w399838.w930260.w213904 ((w399838.w930260.w943200 D₀).v873474 ((w399838.w930260.w943200 t₀).v873474 ((w399838.w930260.w943200 H₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 (w399838.w930260.w943200 n))))) (w399838.w930260.v836415 34) w399838.w930260.w943200 fun k => ∀ W D ι l, v364617 n W D → w748115 D₀ D ι W W → w060009 ι l t₀ → ∃ H φ ψ ι',
      w670450 n (W ^ k) D H l φ ψ (w343542 ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ w748115 H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ w137743 D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.w067924 b s₀)).elim⟩
  obtain ⟨⟨w757043, w549527⟩, ⟨M, d₀⟩, ⟨R, z⟩, w187536⟩ := w399838.W.w374256.v073241 Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨w915672, h⟩, w905775, w⟩ := w187536 _ (.inl rfl) h₀, w187536 _ (.inr rfl) Y.v958648, w618390 h n, w869685 w n
  obtain ⟨i, w324884, w674330, w399631⟩ : ∃ i : ℕ, w399838.w930260.w588642 (w399838.w930260.w943200 (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (w399838.w930260.w943200 i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .w309973 le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (w915672 + 1) * (w905775 + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, w042049⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := w060009.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, w253539, w373349⟩ := v708161 Y tt b xl ⟨p1, p2⟩ w924829 sp
  obtain ⟨Λ, e, w910061⟩ := w387164 Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm w253539 w373349
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := w596892 (b := 0) t le_rfl W.zero_le
  have w507647 : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (w258029 t le_rfl)
  have dl := w278755 a3 ((u _).trans (w481435 (j := i) t (by omega)))
  have dp := w278755 (sat _ _ _ w042049) ((u _).trans (w481435 (j := i) t (by omega)))
  have w845117 := w278755 (sat _ _ _ (e ▸ v481606 b.1 d₀)) (((Nat.mul_le_mul_left W (w258029 t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (w481435 (j := i) t (by omega)))
  have w187560 := (inv_le_iff_one_le_mul₀ Y.q0).1 (w674330.2.trans w507647)
  have w476996 : w343542 ι *ᵥ c₀ ∈ span ℝ (w381933 D l (W ^ i)) := (span_le (p := comap (w343542 ι).mulVecLin (span ℝ (w381933 D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, w450000, w456038, d⟩ := w528726 b.1
    have a3 := w402252 tt b xl a1
    have m := Y.v509008 w347119
    have v := w715038 s₀ o.2.1 b (w343542 φ₀ *ᵥ H₀.y₀ + c₀) (w283547 a)
    have m' := (w130284 (b.2.2.2.1 _ m.1)).w374192 (w343542 ι *ᵥ w283547 a)
    rw [w564210, w564210, w139089 (v := w283547 a) (a1.2 _ m.2)] at v
    change w343542 ι *ᵥ w729349 (w684624 a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 w450000.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg w729349 e).trans
      ((w210580 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (w506176 ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((w139089 ((smul_mem _ (k : ℝ) a3).2 _ ((w365676 xl.1 _).trans (congrArg _ m.2)))).symm.trans (w857025 _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (w052607 o.v224196 (w977868 o.v224196 k.cast_nonneg ((Nat.cast_le.2 w456038).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (w951349 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (w052607 o.v224196 (w548571 o.1 o.v224196) (w548571 le_rfl o.v224196) R.cast_nonneg)))) m').trans (w487574 o.v224196 (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace w507647 := w674330.1.trans w507647
  rw [pow_mul]
  generalize W ^ i = W at o w507647 dl dp w845117 w187560 w476996
  obtain ⟨x, m, w456816⟩ := h W D l _ o Λ.i dl (w915273.v509008 Λ w347119)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow w915672.succ_ne_zero W)) w456816
  obtain ⟨y, m', rfl⟩ := w915273.w020667 Λ m.1 m.2
  obtain ⟨k, w450000, w807418⟩ := w915273.w807418 Λ dp w187560 m'
  have w247127 := Nat.le_self_pow (by omega : 3 + (w915672 + 1) * (w905775 + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have w685942 := (w739387 hn (o.2.2.2.trans w247127) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (w915672 + 1), ← smul_mem_iff _ w450000, ← w915273.v385814 Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact w807418 _ v a) (apply_mem_span_image_of_mem_span (k • (w343542 ψ).mulVecLin)
      (w620905 B (mem_top (x := w343542 φ *ᵥ u))))).trans
    (Nat.cast_le.2 (w481435 (o.2.2.2.trans w247127) (Nat.le_succ _)))
  replace w247127 := w247127.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono w247127, ⟨hn, Λ.S.hom.1, w685942, o.2.2.2.trans w247127⟩, d1, sat _ _, w278755 dp w247127, w278755 dl w247127,
    w507647.trans (Nat.cast_le.2 w247127), w187560.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w247127) Y.q0.le), w768379 w247127 w476996⟩, e,
    w910061 _ _ (w278755 w845117 w247127) w685942⟩
theorem w815519 (w924829 : F.w311857) (sp : w234091.w792789) (w : w349292) (z : w017897) (cn : w537372) (h : w325972) : w678076 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.w825663
  have Y : w915273 D₀ H₀ t₀ φ₀ ((q • w825663 H₀.L ℚ)⁻¹ * (φ₀ᵀ * w825663 D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (w084195 H₀.mem)).isUnit)⟩
  have w757043 := (w399838.W.w374256.v073241 Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, w915672, c⟩ := w083241 w924829 sp w h Y tt s₀ n, w727742 w h cn n, w341605 w z n
  refine ⟨(2 * c1 + 1) * (c2 + w915672 + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := w344716 i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := w492764 (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : w060009 (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (v791575.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + w915672 + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + w915672 + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (w481435 (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (w481435 (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨w278755 r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (w215005 Y tt e' xl).1, w278755 I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, w780697, w991243⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans w780697⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (w991243 _ (by omega))⟩, fun γ m e => (I.v163401 (v.1 m) e).imp fun _ a =>
      ⟨a.2, (w411693 _ _).trans (I.w828527 (v.1 m) e)⟩, k⟩
  obtain ⟨u1, w780697, w991243⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => w871686 (a (w871686 s w780697)) (w991243 _ (by omega)))
    fun a s => w871686 (a (w871686 s w780697)) (w991243 _ (by omega))
end w581521.w569026.w449706
