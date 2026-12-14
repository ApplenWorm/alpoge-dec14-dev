import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w693077

section w877358

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526) (P : w877358 k F)
include hC

theorem w522516 {a : F} (ha : P.v494659 0 a) (w573381 : P.val a ≠ 0) : a ≠ 0 ∧ P.v121985 a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact w573381 ((P.v089108 hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.v385516 hC ha0 ha).mp w573381⟩

theorem w088452 {a a' : F} (ha : P.v494659 0 a) (ha' : P.v494659 0 a') : P.v494659 0 (a * a') := by
  simpa using P.w058150 hC.w633397 ha ha'

theorem w859807 {x x' a1 a2 : F} (e : k) (hx : P.v494659 0 x) (hx' : P.v494659 0 x') (h1 : P.v494659 0 a1)
    (h2 : P.v494659 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.w252861 k F P 0
  have g1 := w088452 hC P hx h1
  have g2 := w088452 hC P hx' h2
  have ge := P.w133803 hC.w041664 e
  rw [P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hA _ _ ge g1) g2,
    P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 ge g1,
    P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526,
    P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hx h1,
    P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hx' h2]

theorem w770981 {x x' : F} {r : k} (hx : P.v494659 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (w573381 : P.val x ≠ 0) (hsub : P.v121985 (x - algebraMap k F (P.val x)) = 1) :
    P.v121985 (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := w030724.w734117 (F := F)
  obtain ⟨hx0, hxo⟩ := w522516 hC P hx w573381
  have w112245 : ∀ s : k, P.v494659 0 (x - algebraMap k F s) := fun s =>
    P.w305260 hC.w633397 hC.w252861 hx (P.w133803 hC.w041664 s)
  have w107972 : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.v701206 hC hx (P.w133803 hC.w041664 s),
      P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
  have w472461 : ∀ s : k, P.v121985 (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (w522516 hC P (w112245 s) (by rw [w107972]; exact sub_ne_zero.mpr h)).2
  have w713276 : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := w472461 s
      rw [ite_eq_left hs, h, P.v511322] at h1
      exact absurd h1 (by norm_num)
    · exact (w522516 hC P (w112245 s) (by rw [w107972]; exact sub_ne_zero.mpr hs)).1 h
  have w728137 : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at w728137
    exact mul_ne_zero (w713276 r) (w713276 (-r)) w728137.symm
  have key := congrArg P.v121985 w728137
  rw [hC.w633397 k F P _ _ hx0 hdiff, hC.w633397 k F P _ _ (w713276 r) (w713276 (-r)), hxo, w472461, w472461,
    zero_add] at key
  rw [key]
  have w227885 : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) w227885
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem w007417 (X : Frame k F) {x x' a : F} {s : k} (hx : P.v494659 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.v121985 (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.v494659 0 a) :
    2 * s ^ 2 * X.v163401 P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := w030724.w734117 (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have w333658 : z ≠ 0 := fun h => by
    rw [h, P.v511322] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := w522516 hC P hx (by rw [hxs]; exact hs)
  have hw : P.v494659 0 (x + algebraMap k F s) := hC.w252861 k F P 0 _ _ hx (P.w133803 hC.w041664 s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hx (P.w133803 hC.w041664 s),
      P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := w522516 hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have w728137 : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, w728137]
    field_simp
  have w937357 : P.v494659 (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.v121985 a := (P.w428718 ha0).mp ha
      rw [P.w620740 hC.w633397 (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 w333658) hw0),
        hC.w633397 k F P _ _ ha0 hD0, hC.w633397 k F P _ _ (mul_ne_zero hx0 w333658) hw0,
        hC.w633397 k F P _ _ hx0 w333658, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.w359461 k F X P z _ hsub w937357, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.v121985 (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.w633397 k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.v834441 hC ha (mul_ne_zero hx0 hw0) h2,
    P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hx hw, hxs, hwv]
  field_simp

end w877358

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (hC : w325526)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : w877358 Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.v494659 0 a ∧ y'.v494659 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (w538510 : x ∈ O) (w561123 : x' ∈ O)
  (w573381 : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO w538510 w561123 w573381

theorem w479701 {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, w291978, w677075, w085552⟩ := w573381
  constructor
  · rw [w859807 hC y e (hO x w538510).1 (hO x' w561123).1 (hO a1 h1).1 (hO a2 h2).1, hv1, w677075]
  · rw [w859807 hC y' e (hO x w538510).2.1 (hO x' w561123).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, w291978, w085552]
    ring

theorem w480407 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := w479701 hC b hO w538510 w561123 w573381 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, w747348, w887293⟩ := hO a1 h1
  obtain ⟨-, -, w583709, w493100⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ w747348 w887293) (Valuation.map_add_le _ w583709 w493100)

theorem v812981 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := w479701 hC b hO w538510 w561123 w573381 (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (w480407 hC b hO w538510 w561123 w573381 hsplit ‹_›) (by simp)

theorem w940448 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (w081924 : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := v812981 hC b hO w538510 w561123 w573381 hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := v812981 hC b hO w538510 w561123 w573381 hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have w367731 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), w081924 _ h2 _ (hmul _ w538510 _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ w367731]
    linear_combination -hk

end Ring

end w693077

open w693077 in
theorem w633706 : w529741 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.w482450
  have : CharZero Ω := w030724.w734117 (F := F)
  have : CharZero L := hB.char
  have w245098 : w887255 X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨w257393, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, w383240, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.w224517 β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.v263823 c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have w664804 : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have w961052 : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have w652731 : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right w664804 w961052
  have w538510 : M.par β ∈ M.v129527 β := (hpre.par β).1
  have w561123 : M.par (S.w224517 β) ∈ M.v129527 β := M.w873980 β ▸ (hpre.par (S.w224517 β)).1
  have hvx : M.v (S.w224517 β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.w224517 β).1) hc
    rw [Valuation.map_mul, w383240, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.w698470 b.1 β s := fun s hs =>
    ⟨hs ▸ w961052, fun _ => hvx ▸ hs ▸ w652731⟩
  obtain ⟨y, ⟨hy, hyv⟩, w003997⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', w472099⟩, w074803⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have w227885 : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : w877358 Ω F, M.Over y'' β → ∀ a ∈ M.v129527 β, b.1 (y''.val a) ≤ 1 := by
    intro y'' w417329 a ha
    have h := (w245098.value β a ha).2 y'' w417329
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.v179990 _)
  have hO : ∀ a ∈ M.v129527 β, y.v494659 0 a ∧ y'.v494659 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have w876104 : ∀ y'' : w877358 Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.w224517 β)) = r ^ 2 := by
    intro y'' w417329
    rw [← y''.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (w538510.1 y'' w417329) (w561123.1 y'' w417329), hc,
      y''.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
  have w573381 : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.w224517 β)) = r ∧
      y'.val (M.par (S.w224517 β)) = -r := by
    refine ⟨hyv, w472099, ?_, ?_⟩
    · have h := w876104 y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := w876104 y' hy'
      rw [w472099] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => w227885 (hyv.symm.trans (h ▸ w472099)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' w417329
    obtain ⟨hm, hsub⟩ := w257393 y'' w417329
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [w770981 hC y'' (w538510.1 y'' w417329) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (w003997 y'' ⟨w417329, h⟩)
        · exact Or.inr (w074803 y'' ⟨w417329, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr w472099
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.v328374 (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact w940448 hC b.1 hO w538510 w561123 w573381 hsplit (fun e he => M.w766522 hC hpre.tow398337 β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' w417329 a ha
    rw [w289150.gen, ite_eq_left hβ]
    rcases w417329 with rfl | w417329
    · have h := w007417 hC y'' X (w538510.1 y'' hy) hyv hr0 (by have := (w257393 y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at w417329
      subst w417329
      have h := w007417 hC y'' X (w538510.1 y'' hy') w472099 (neg_ne_zero.mpr hr0)
        (by have := (w257393 y'' hy').2; rwa [w472099] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end w439130.w893729.v024315
