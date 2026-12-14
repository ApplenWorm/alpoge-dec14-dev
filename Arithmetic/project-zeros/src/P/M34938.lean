module
public import P.M15198
public import P.M88908
import P.M78089

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem v395425 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v033979 d n C₀ j a c → v599322 d n C₀ j a' C' := by
  obtain ⟨r, b, hloc⟩ := w490908 n h₀ (a' + 1)
  refine ⟨b + a' + 3 + r, fun c => ?_⟩
  obtain ⟨C₁, w562577⟩ := w819135 (n := n) hA h₀ r 3 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [w803629, h, w562577, w073250 (n := n) hA h₀ 4, hloc, w592151 n h₀, w329168 n h₀,
    w825825 (b + a' + 3), w825825 (b + 1), w639933 3 (a' + 1), w687751 1 C₁]
    with s hs h w562577 hcop hloc hper small one one' w109547 w513829 𝒮
  set q := s.v115716 n C₀ (ex n j + 1)
  set q' := s.v115716 n C₀ (ex n (j + 1) + 1)
  set e := s.w485201 (b + a' + 3)
  have hl := hs.w885716
  obtain ⟨l, y, hy, w072617⟩ := h 𝒮
  obtain ⟨yo, hyo⟩ := w788320 w072617
  obtain ⟨l', hl'⟩ := w774018 q' (v558972 q l)
  obtain ⟨B, hBX, w166854⟩ := w060629 (s.w361384 n C₀ _) (s.w361384 n C₀ _) hl'
  have hu : w369767 (v908891 (v724479 q l) (v724479 q' l')) :=
    hBX ▸ w166854 ▸ B.w405995 (s.w361384 n C₀ _) (s.w361384 n C₀ _)
  obtain ⟨hX, hX', hi⟩ := w250976.1 hu
  have hW : w369767 (v156606 (v724479 q l) (w136914 (v724479 q' l'))) :=
    w515275 hX (hi.mono (fun _ _ e => e) fun _ _ e => by simp only [w136914, e])
  obtain ⟨w, hw, w305471⟩ := w562577 𝒮 (v724479 q' l') (v156606 (v724479 q l) (w136914 (v724479 q' l'))) y
    (fun p => yo p (v724479 q l)) hX'.1 hW (small _ (w222813 n j)) hy
  have hcop := hcop 𝒮 w _ _ (fun p => w831599 (v724479 q' l') (s.w687699 r • yo p (v724479 q l) ⊞₂
    s.w900349 • w851296 (𝒮 p).W (v156606 (v724479 q l) (w136914 (v724479 q' l')))))
    hw le_rfl (by linarith [hs.w643295])
  refine ⟨l', w, hw, ((hyo.v873474 w305471).v873474 hcop).mono ?_ fun p hp => ?_⟩
  · linarith [hs.w841343 (show a' + 1 ≤ b + a' + 3 + r by omega), hs.w086418 a', hs.w317451 (a' + 1),
      hs.w685472 (show 1 ≤ 4 by omega)]
  obtain ⟨⟨⟨w800729, w229796, w738747⟩, w080424⟩, hpr⟩ := hp
  have tr : s.t ^ r * dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo p (v724479 q l))) ≤ e * s.lam := by
    refine (mul_le_mul_of_nonneg_left w738747 (pow_nonneg hs.w162176.le r)).trans_eq ?_
    rw [← mul_assoc, hs.w318629]
  have w986238 := mul_le_mul_of_nonneg_right (hs.w841343 (show b ≤ b + a' + 3 + r by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.w841343 (show b + 1 ≤ b + a' + 3 + r by omega)) hl.le
  have w779527 := mul_le_mul_of_nonneg_right (hs.w086418 b) hl.le
  have eb' := mul_le_mul_of_nonneg_right (hs.w644248 (show b < b + a' + 3 by omega)) hl.le
  have w382967 := mul_le_mul_of_nonneg_right (hs.w644248 (show a' + 1 < b + a' + 3 by omega)) hl.le
  have w644468 := mul_le_mul_of_nonneg_right (hs.w086418 a') hl.le
  have w748634 := hs.w827727 4
  obtain ⟨yh, mid, hd⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) (v724479 q l) (v724479 q' l')
    (w800729.mono w986238)
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ w800729 w229796).mono (by linarith)) hu (by linarith)
  refine ⟨yh, mid.mono (by linarith), fun E hE => ?_⟩
  have := dist_triangle (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 (v724479 q' l') (s.w687699 r • yo p (v724479 q l) ⊞₂
    s.w900349 • w851296 (𝒮 p).W (v156606 (v724479 q l) (w136914 (v724479 q' l')))))) ((𝒮 p).v133105 (yh E))
  rw [(𝒮 p).w739804] at this
  linarith [hd E hE]

theorem v715385 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v599322 d n C₀ j a c → w647204 d n C₀ j a c → v817492 d n C₀ j a' C' := by
  obtain ⟨b, h4⟩ := w785427 n h₀ (a' + 1)
  refine ⟨b + a' + 3, fun c => ?_⟩
  obtain ⟨C₁, w046396⟩ := w508889 hA h₀ 5
  obtain ⟨C₂, w601594⟩ := w972466 (n := n) hA h₀ 5 (c + C₁ + 2) (by norm_num)
  refine ⟨C₂, fun h3 w721173 => ?_⟩
  filter_upwards [w803629, h3, w721173, w046396, w601594, h4, w329168 n h₀,
    w348425 n h₀, w023869 n h₀,
    w172689 n (C₀ := C₀) (by omega), w825825 (b + a' + 3), w639933 2 (a' + 1), w687751 1 (c + 1)]
    with s hs h3 w721173 w046396 w601594 h4 small hat w604799 hb one w109547 w513829 𝒮
  set q' := s.v115716 n C₀ (ex n (j + 1) + 1)
  set a := b + a' + 3
  have hl := hs.w885716
  obtain ⟨l, y, hy, w072617⟩ := h3 𝒮
  obtain ⟨l₂, hl₂⟩ := w774018 (s.v115716 n C₀ 1) (v558972 q' l)
  obtain ⟨B, rfl, rfl⟩ := w060629 (s.w361384 n C₀ _) (s.w361384 n C₀ 1) hl₂
  obtain ⟨G, hG, w816495⟩ := w721173 𝒮 (w136914 B.Y) (w604799 1 B.w369714 le_rfl) fun ω =>
    (w564940 B.Y ω).trans (by exact_mod_cast w622667 hb (w503898 n j))
  have w726199 := hG.smul hA s.w900349
  rw [hs.w900349] at w726199
  have h₁ : s.lam * (100 * s.t) ≤ s.lam * s.t ^ 2 := mul_le_mul_of_nonneg_left hs.w772309 hl.le
  have h₂ : 100 * s.lam ≤ s.lam * s.lam := mul_le_mul_of_nonneg_right hs.w641148 hl.le
  have hc : s.lam ^ c ≤ s.lam ^ (c + 1) := hs.v049081 c.le_succ
  obtain ⟨w882505, hzt, -, w022743⟩ := w046396 y (s.w900349 • G) _ _ _ _ hy w726199 (hs.v049081 (by norm_num))
    (by linarith [hs.w941266, hs.v049081 (show 2 ≤ 5 by norm_num)]) (by linarith [hs.w603497])
    (by rw [← pow_succ']; linarith [hs.w603497])
  have hQ : w953472 (s.w485201 a) fun p => ∃ z : {z : (𝒮 p).W.M.F // v050344 (v908891 B.X B.Y) z},
      (∃ yh : (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F,
        (∀ E, w648824 s E (w136914 B.X) → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yh E)) ≤ s.w485201 a * s.lam) ∧
        ∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) →
          dist z.1 (yh E₁ ⊞₂ s.w900349 • (𝒮 p).T.G j E₂) ≤ 4 * (s.w485201 a * s.lam) + 1) ∧
      (s.w485201 a * s.lam ≤ s.w485201 b * s.lam → w225675 (w962033 (w430135 (w938979 s.v066965 s.lam) B z.1)) ≤ s.w485201 b * s.lam →
        w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z.1))) ≤ s.w485201 b * s.lam →
        ∀ E, w648824 s E (w136914 B.w864864) → dist (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B z.1)) ((𝒮 p).T.q j E) ≤
          s.w485201 (a' + 1) * s.lam) :=
    w072617.mono le_rfl fun p ⟨yh, mid, w305471⟩ => by
      obtain ⟨z, w001209, nz, fin⟩ := h4 p (𝒮 p).W (𝒮 p).T j hj B _ yh mid
      exact ⟨⟨z, w001209⟩, ⟨yh, w305471, nz⟩, fin⟩
  have : ∀ p : w353565 C₀ s.J, Nonempty {z : (𝒮 p).W.M.F // v050344 (v908891 B.X B.Y) z} :=
    fun _ => ⟨⟨0, w918122 _⟩⟩
  obtain ⟨w226452, w884877⟩ := w788320 hQ
  have ht : s.lam ^ c + s.lam * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    rw [← pow_succ']
    linarith [hs.w165315 (show c < c + C₁ + 2 by omega),
      hs.w165315 (show c + 1 < c + C₁ + 2 by omega),
      hs.w165315 (show C₁ < c + C₁ + 2 by omega), hs.v523752 (c + C₁ + 2)]
  have hR : 4 * (s.lam ^ 4 + s.lam * (s.t + 1) + 1) ≤ s.lam ^ 5 := by
    linarith [hs.w165315 (show 4 < 5 by omega), hs.v049081 (show 2 ≤ 4 by omega), hs.v523752 4,
      hs.w941266, h₁, h₂]
  obtain ⟨w, hw, -, -, w250497⟩ := w601594 𝒮 B w882505 _ (fun p => (w226452 p).1)
    (s.w361384 n C₀ _) (s.w361384 n C₀ 1)
    (small _ (w222813 n (j + 1))) (small 1 (by omega)) (hzt.mono le_rfl ht) hR fun p => (w226452 p).2
  refine ⟨B.w688841, w, hw, (((w884877.v873474 w816495).v873474 w022743).v873474 w250497).mono ?_ fun p hp E hE => ?_⟩
  · linarith [hs.w644248 (show a' + 1 < a by omega), hs.w086418 a',
      hs.w317451 a, hs.w685472 (show 1 ≤ 5 by omega)]
  obtain ⟨⟨⟨⟨⟨yh, w722886, nz⟩, fin⟩, w268925⟩, w042980⟩, w₁, w₂, w₃⟩ := hp
  obtain ⟨E₁, w371426⟩ := hat (ex n (j + 1) + 1) B.w688841 (by omega) p
  obtain ⟨E₂, w463963⟩ := hat 1 B.w369714 le_rfl p
  rw [v746865.w817772] at w042980
  have d₁ := w933315 (A.w420401 p.1 y) (s.w900349 • A.w420401 p.1 G) ((𝒮 p).v133105 (yh E₁))
    (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E₂))
  rw [w903466.v039638, hs.w900349] at d₁
  have d₂ := nz E₁ E₂ w371426 w463963
  rw [← (𝒮 p).w739804, w379801.w046540, w379801.w460046, dist_comm] at d₂
  have d₃ := dist_triangle4 (A.w420401 p.1 w882505) (A.w420401 p.1 y ⊞₂ s.w900349 • A.w420401 p.1 G)
    ((𝒮 p).v133105 (yh E₁) ⊞₂ s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E₂)) ((𝒮 p).v133105 (w226452 p).1)
  have hD := mul_le_mul_of_nonneg_left (w268925 E₂ w463963) hl.le
  have w986238 := mul_le_mul_of_nonneg_right (hs.w644248 (show b < a by omega)) hl.le
  have ea' := mul_le_mul_of_nonneg_right (hs.w644248 (show a' + 1 < a by omega)) hl.le
  have e₀ : 3 * dist (A.w420401 p.1 w882505) ((𝒮 p).v133105 (w226452 p).1) + 20 ≤ 44 * (s.w485201 a * s.lam) := by
    linarith [w722886 E₁ w371426, hs.w827727 5]
  have w733864 := fin (mul_le_mul_of_nonneg_right (hs.w841343 (show b ≤ a by omega)) hl.le)
    (w₂.trans (by linarith))
    (w₃.trans (by linarith)) _ (hE.w205776 (w138557 (w256805 (s.w361384 n C₀ _) B.w688841).1) (B.g 6))
  rw [← ((𝒮 p).T.w146884 j hj).eqv (B.g 6) E hE.1, ← (𝒮 p).w739804, w379801.w787094] at w733864
  rw [← _root_.dist_smul (B.g 6)]
  linarith [dist_triangle (B.g 6 • A.w420401 p.1 w)
    ((𝒮 p).v133105 (w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B (w226452 p).1)))
    (B.g 6 • (𝒮 p).v133105 ((𝒮 p).T.q j E)), mul_le_mul_of_nonneg_right (hs.w086418 a') hl.le]

theorem w803773 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, v817492 d n C₀ j a c → w647204 d n C₀ (j + 1) a' C' := by
  obtain ⟨r, hloc⟩ := w403081 n h₀ (a' + 1)
  refine ⟨a' + 2 + r, fun c => ?_⟩
  obtain ⟨C₁, w562577⟩ := w819135 (n := n) hA h₀ r 5 c (by norm_num)
  refine ⟨C₁, fun h => ?_⟩
  filter_upwards [w803629, h, w562577, hloc, w769984 (n := n) hA h₀ 1, w003574 n, w329168 n h₀,
    w639933 6 (a' + 1)] with s hs h w562577 hloc w409173 hG small w109547 𝒮 V w604799 hV
  set q' := s.v115716 n C₀ (ex n (j + 1) + 1)
  have hl := hs.w885716
  have hj' : j + 1 ≤ n := hj
  obtain ⟨l, y, hy, hlift⟩ := h 𝒮
  obtain ⟨I, hI⟩ := w604799.1
  obtain ⟨g, l', hl', hg⟩ := w025352 q' l I
  have hX := w256805 (s.w361384 n C₀ (ex n (j + 1) + 1)) l'
  have hi : Indep (v724479 q' l') V :=
    w188743 (w542097 q' l') hI (Finset.disjoint_singleton_left.2 hl')
  have hlift' := hlift.g (fun p => ((𝒮 p).T.w146884 j hj).eqv)
    (w138557 (w256805 (s.w361384 n C₀ _) l).1) g
  have hV' : w205776 g (w136914 (v724479 q' l)) = w136914 (v724479 q' l') := by rw [← hg]; rfl
  rw [hV'] at hlift'
  choose E₀ w636585 hd using fun p : w353565 C₀ s.J =>
    hloc p (𝒮 p).W (𝒮 p).T j hj (v724479 q' l') V hX hi w604799 hV
  obtain ⟨w, hw, w305471⟩ := w562577 𝒮 V (v156606 (v724479 q' l') V) (g • y)
    (fun p => (𝒮 p).T.q j (E₀ p)) w604799.1
    (w515275 hX hi) (small _ (w222813 n (j + 1))) (hy.g hA g)
  set k := (s.lam⁻¹).toNNReal
  have hk : (k : ℝ) = s.lam⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hl.le)
  have w794563 : k * s.w900349 = 1 := NNReal.eq
    (by rw [NNReal.coe_mul, hk, hs.w900349, NNReal.coe_one, inv_mul_cancel₀ hl.ne'])
  have lift : w076961 𝒮 (s.w485201 (a' + 2 + r) + 2 * s.w109547 1)
      (s.w485201 (a' + 2) + 3 * s.w109547 1 + s.w485201 (a' + 1)) (k • w)
      (fun p => (𝒮 p).T.G (j + 1)) V := (hlift'.v873474 w305471).mono le_rfl fun p ⟨h₁, h₂⟩ E hE => by
    have e₁ : (𝒮 p).v133105 ((𝒮 p).T.G (j + 1) E) = k • (𝒮 p).v133105 (s.w900349 • (𝒮 p).T.G (j + 1) E) := by
      rw [w379801.w460046, smul_smul, w794563, one_smul]
    rw [v746865.w817772, e₁, w903466.v039638, hk, inv_mul_le_iff₀ hl]
    have tr : s.t ^ r * dist (A.w420401 p.1 (g • y)) ((𝒮 p).v133105 ((𝒮 p).T.q j (E₀ p))) ≤
        s.w485201 (a' + 2) * s.lam := by
      refine (mul_le_mul_of_nonneg_left (h₁ _ (w636585 p)) (pow_nonneg hs.w162176.le r)).trans_eq ?_
      rw [← mul_assoc, hs.w318629]
    have h₃ := hd p E hE
    rw [← (𝒮 p).w739804] at h₃
    linarith [dist_triangle (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 V (s.w687699 r • (𝒮 p).T.q j (E₀ p) ⊞₂
      s.w900349 • w851296 (𝒮 p).W (v156606 (v724479 q' l') V))))
      ((𝒮 p).v133105 (s.w900349 • (𝒮 p).T.G (j + 1) E)), hs.w424891]
  have e₂ := hs.w841343 (show a' + 1 ≤ a' + 2 by omega)
  have e₃ := hs.w841343 (show a' + 1 ≤ a' + 2 + r by omega)
  have e₄ := hs.w952470 (show 0 < a' + 1 by omega)
  have e₅ := hs.w086418 a'
  have t₁ := hs.w606793 1
  obtain ⟨y', hy', hl'⟩ := w409173 𝒮 _ _ _ _ (k • w) _ V
    (fun p E hE => ⟨((𝒮 p).T.w804817 (j + 1) hj' E hE).2,
    hG (𝒮 p).T (j + 1) hj' E hE, (((𝒮 p).T.w907751 (j + 1) hj').w252960 E hE).v463997⟩) w604799 (by linarith)
    (by linarith) (hw.smul hA k) lift
  refine ⟨y', hy'.mono le_rfl ?_, hl'.mono (by linarith) (by linarith)⟩
  rw [hk]
  exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hs.v207317)

end w357961.w080701.v887503
