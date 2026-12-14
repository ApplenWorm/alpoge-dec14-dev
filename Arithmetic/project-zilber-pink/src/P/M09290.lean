module

public import P.M75099
public import P.M22128
import P.M78089

namespace w357961.w534253.w357961.w080701.v887503
export _root_.w357961.w080701.v887503 (w885911 w803629 w937791 w256805)
end w357961.w534253.w357961.w080701.v887503
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w339979 w082794 w508889 w405871 w586893)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (v066965 w109547)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.v887503
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.v887503
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

namespace w885911
open _root_.w357961.w080701.v887503.w885911
variable {s : Sc} (h : w885911 s)
include h
theorem w900349 : (s.w900349 : ℝ) = s.lam := Real.coe_toNNReal _ h.w885716.le

theorem w687699 (r : ℕ) : (s.w687699 r : ℝ) = s.t ^ r := Real.coe_toNNReal _ (pow_nonneg h.w162176.le r)

theorem w536597 : 0 < s.v066965 ∧ s.v066965 ≤ 1 := by
  have ht : 1 ≤ s.t := by linarith [h.t]
  exact ⟨by unfold Sc.v066965; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)⟩

theorem w521046 : (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  rw [w999028, Real.coe_toNNReal', v579514]
  exact max_le (by nlinarith [h.w536597, h.w885716]) (by linarith [h.w885716])

theorem w433810 : v489123 s.v066965 ≤ s.v066965 := by
  obtain ⟨h0, h1⟩ := h.w536597
  have hd : 0 < 1 - s.v066965 / 4 := by linarith
  rw [v489123]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

end w885911

def v721114 (s : Sc) (q : ℕ) : Prop := 400 * Real.log q ≤ s.t ^ 2
theorem w329168 (n : ℕ) (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in v620471, ∀ k ≤ 2 * n + 51, v721114 s (s.v115716 n C₀ k) :=
  (w937791 n (by omega) (2 * n + 51)).mono fun _ h k hk => h k hk

theorem w222813 (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by
  unfold ex; omega

theorem w503898 (n j : ℕ) : 1 ≤ ex n j := by
  unfold ex; omega

theorem w622667 {s : Sc} (h : 1 ≤ s.v929462 n C₀) {k k' : ℕ} (hk : k ≤ k') :
    s.v115716 n C₀ k ≤ s.v115716 n C₀ k' :=
  Nat.add_le_add_right (Nat.pow_le_pow_right h hk) 2

theorem w023869 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ k l, 1 ≤ k →
    w323743 s n C₀ (w136914 (v724479 (s.v115716 n C₀ k) l)) := by
  filter_upwards [w742222 n (C₀ := C₀) (by omega)] with s w104601 k l hk
  exact w104601 _ _ ((Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _))
    (w256805 (Nat.le_add_left 2 _) l)

theorem w348425 (n : ℕ) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ k l, 1 ≤ k → ∀ p : w353565 C₀ s.J,
    ∃ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w648824 s E (w136914 (v724479 (s.v115716 n C₀ k) l)) := by
  filter_upwards [w023869 n h₀, w323743.hat] with s w104601 hat k l hk p using hat (w104601 k l hk) p

theorem w003574 (n : ℕ) : ∀ᶠ s : Sc in v620471, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p}
    (T : v298554 W n s.lam s.v066965), ∀ j ≤ n, ∀ E, w369767 E → w225675 (T.G j E) ≤ 1 := by
  filter_upwards [w803629, w028810 n] with s h hn p _ _ W T j hj E hE
  have h0 : 0 ≤ v489123 s.v066965 := by
    rw [v489123]; apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith [h.w536597.2])]; linarith [h.w536597.1]
  have hη : (j : ℝ) * v489123 s.v066965 ≤ 1 :=
    calc (j : ℝ) * v489123 s.v066965 ≤ s.t * s.v066965 := by
          gcongr; exacts [h.w162176.le, (Nat.cast_le.2 hj).trans hn, h.w433810]
      _ = s.t⁻¹ := by rw [Sc.v066965, ← Sc.t]; field_simp [h.w162176.ne']
      _ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.t])
  nlinarith [(T.w804817 j hj E hE).1, w603083 (T.G j E)]

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]
omit [v767560 X] in
theorem w572884 (x y : X) : w225675 x ≤ w225675 y + dist x y := by
  rw [w225675, w225675, add_comm]; exact dist_triangle x y 0

theorem w342624 (x y : X) : w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
  nlinarith [w909958 x y, w248048 x y, le_abs_self (w530770 x y), w603083 (x ⊞₂ y),
    w603083 x, w603083 y]

variable [MulAction w328301 X] [IsIsometricSMul w328301 X] [SMulCommClass w328301 ℝ≥0 X]
theorem w348128 {Γ : Type} (Z : w131897 → Γ) (u : X) : v050344 Z (w831599 Z u) :=
  v767560.w441289 ((w140289 Z).1.w014900 (w140289 Z).2) u

theorem w918122 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : X) :=
  fun g _ => w834850 g

end Cone

variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem w118736 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ {q : ℕ} [NeZero q] (W : w131897 → ZMod q)
    (u : A.M.F) (R D : ℝ), w369767 W → v721114 s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧
      w225675 v ≤ w225675 u + s.lam * s.t / 20 + 2 ∧ w953472 (s.w109547 1) fun p : w353565 C₀ s.J =>
        dist (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W) ≤ 2 := by
  obtain ⟨w929030, hF0⟩ := w082794 hA 2
  obtain ⟨w450218, hB0⟩ := w508889 hA h₀ (c + 3)
  refine ⟨w929030 + w450218 + 2, ?_⟩
  filter_upwards [hF0, hB0, w803629, w687751 1 (w929030 + 1)] with s hF hB h w513829 q _ W u R D hW hq hu hR hD
  clear hF0 hB0
  have hl := h.w885716
  have hH : H W ≤ s.t ^ 2 / 400 := by rw [hW.H, ZMod.card]; unfold v721114 at hq; linarith
  obtain ⟨w, hw, w080424⟩ := hF W hW.1 (by nlinarith)
  have w221939 := hw.smul hA s.w900349
  rw [h.w900349, ← pow_succ'] at w221939
  have w667311 : s.lam * s.w109547 2 = s.w109547 1 := by unfold Sc.w109547; field_simp
  have w824006 : w225675 (w851296 A.tow058570 W) ≤ s.t / 20 := by
    nlinarith [w761826 (W := A.tow058570) hW.1, w603083 (w851296 A.tow058570 W), h.w162176]
  obtain ⟨v, w573381, w269440, mv⟩ := hB u _ R _ D _ hu w221939 (hR.trans (h.v049081 (by omega)))
    (by nlinarith [h.w941266, h.v049081 (show 2 ≤ c + 3 by omega)])
    (hD.trans h.w603497) (by linarith [h.w603497])
  have t1 := h.w827727 1
  have w823203 := h.w685472 (show 1 ≤ c + 3 by omega)
  refine ⟨v, w573381.mono le_rfl ?_, ?_, mv.mono w823203 fun p hp => ?_⟩
  · linarith [h.w720961 (show w929030 + 1 < w929030 + w450218 + 2 by omega) (show w450218 < w929030 + w450218 + 2 by omega)]
  · have e1 := w572884 v (u ⊞₂ s.w900349 • w)
    have e2 := w342624 u (s.w900349 • w)
    rw [w889675, h.w900349] at e2
    have w694113 := mul_le_mul_of_nonneg_left
      ((w572884 w (w851296 A.tow058570 W)).trans (add_le_add w824006 w080424)) hl.le
    nlinarith
  · have w574061 : dist (A.w420401 p.1 (s.w900349 • w)) (s.w900349 • w851296 (A.res p.1) W) ≤ s.w109547 1 := by
      rw [v746865.w817772, ← w405871 p.1 hW.1, w903466.v039638, h.w900349, ← w667311]
      exact mul_le_mul_of_nonneg_left ((w586893 _ _ _).trans w080424) hl.le
    have e := w933315 (A.w420401 p.1 u) (A.w420401 p.1 (s.w900349 • w)) (A.w420401 p.1 u)
      (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self, zero_add] at e
    linarith [dist_triangle (A.w420401 p.1 v) (A.w420401 p.1 u ⊞₂ A.w420401 p.1 (s.w900349 • w))
      (A.w420401 p.1 u ⊞₂ s.w900349 • w851296 (A.res p.1) W)]

theorem w819135 (r k c : ℕ) (hk : 1 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s)
    {Γ : Type} (Z : w131897 → Γ) {q : ℕ} [NeZero q] (W : w131897 → ZMod q) (y : A.M.F)
    (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → w369767 W → v721114 s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧
      w953472 (2 * s.w109547 1) fun p =>
        dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z (s.w687699 r • yo p ⊞₂ s.w900349 • w851296 (𝒮 p).W W))) ≤
          s.t ^ r * dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo p)) + 3 := by
  obtain ⟨C1, w754179⟩ := w118736 hA h₀ (k + 1)
  obtain ⟨w171972, w739633⟩ := w625418 (n := n) hA h₀ (k + 1)
  refine ⟨c + C1 + w171972 + 3, ?_⟩
  filter_upwards [w754179, w739633, w803629, w861565 100 r, w687751 1 (c + C1 + 2)]
    with s h1 h2 h hr w513829 𝒮 Γ Z q _ W y yo w512847 hW hq hy
  clear w754179 w739633
  have hl := h.w885716
  have hρ := hy.smul hA (s.w687699 r)
  rw [h.w687699 r] at hρ
  have hrk (m : ℕ) : s.t ^ r * s.lam ^ m ≤ s.lam ^ (m + 1) / 100 := by
    rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right hr (pow_pos hl m).le, pow_pos hl m]
  have hm := h.w720961 (show c + 1 < c + C1 + 2 by omega) (show C1 < c + C1 + 2 by omega)
  have hB : s.t ^ r * s.lam ^ c + s.lam ^ C1 ≤ s.lam ^ (c + C1 + 2) := by
    linarith [hrk c, h.v523752 (c + 1)]
  obtain ⟨v, w573381, -, mv⟩ := h1 W (s.w687699 r • y) _ _ hW hq hρ
    (by linarith [hrk k, h.v523752 (k + 1)]) (by linarith [h.v523752 C1])
  have hL : s.lam ≤ s.lam ^ (k + 1) := by simpa using h.v049081 (show 1 ≤ k + 1 by omega)
  have hR : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    nlinarith [hrk k, h.w941266, h.v049081 (show 2 ≤ k + 1 by omega), h.w641148]
  obtain ⟨w, hw, -, w383109⟩ := h2 𝒮 Z v _ _ (fun p => s.w687699 r • yo p ⊞₂ s.w900349 • w851296 (𝒮 p).W W) w512847 w573381
    (by linarith [h.v523752 (k + 1)]) (by linarith [h.w643295, h.v523752 C1])
  have w420966 := h.w685472 (show 1 ≤ k + 1 by omega)
  refine ⟨w, hw.mono (by linarith) ?_, (mv.v873474 w383109).mono (by linarith) fun p ⟨hb, hp⟩ => ?_⟩
  · linarith [h.w720961 (show c + C1 + 2 < c + C1 + w171972 + 3 by omega)
      (show w171972 < c + C1 + w171972 + 3 by omega)]
  · rw [w379801.w046540, w379801.w460046, w379801.w460046, w379801.w740514 (𝒮 p) hW.1] at hp
    have e := w933315 (A.w420401 p.1 (s.w687699 r • y)) (s.w900349 • w851296 (A.res p.1) W)
      (s.w687699 r • (𝒮 p).v133105 (yo p)) (s.w900349 • w851296 (A.res p.1) W)
    rw [dist_self, add_zero, v746865.w817772, w903466.v039638, h.w687699] at e
    rw [v746865.w817772] at hb
    linarith [dist_triangle (A.w420401 p.1 v)
      (s.w687699 r • A.w420401 p.1 y ⊞₂ s.w900349 • w851296 (A.res p.1) W)
      (s.w687699 r • (𝒮 p).v133105 (yo p) ⊞₂ s.w900349 • w851296 (A.res p.1) W), h.w827727 (k + 1)]

end w357961.w534253.w357961.w080701.v887503
