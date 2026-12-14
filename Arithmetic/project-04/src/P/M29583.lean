import P.M61470
import P.M05774
set_option autoImplicit false
noncomputable section
namespace w258468.w329800.C
open IntermediateField Set
open w803620 (w387038 w588642 w141995 w927134 w369767 ht w017923 w647261 w414510)
open w258468.C (w608293 w049370 w398963 w841755)
open w740347.w196953.J (w707046)
open Fintype (card)
open scoped Classical

theorem v017346 (w996693 : w258468.C.w243879) (w072485 : w258468.C.w783174) (ext : w258468.C.w745613) (w620623 : w258468.C.w496632) (w988774 : w258468.C.w605964) (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (w840570 : w803620.w931621) : w258468.C.v003300 := by
  intro d B hp k K _ _ _ _ fg σ _ _ z D w357546 _ Θ b w w579066 w733864 cs w774703 kl tb
  obtain ⟨μ, w310890, μ1, μ2, w552374⟩ : ∃ μ : ValuationSubring K → ℕ, (∀ O, (∀ o, b o ∈ O) → 0 < μ O ∧ μ O ≤ w) ∧ (∀ O, ¬ (∀ o, b o ∈ O) → μ O = 0) ∧
      (∀ O, (∀ o, b o ∈ O) → w588642 D O 1 Θ 1 → μ O = 1) ∧ ∀ O, (∀ o, b o ∈ O) → ¬ w588642 D O 1 Θ 1 → μ O = w :=
    ⟨fun O => if ∀ o, b o ∈ O then if w588642 D O 1 Θ 1 then 1 else w else 0, fun O q => by simp only [if_pos q]; split_ifs <;> omega, fun O q => if_neg q,
      fun O q q' => (if_pos q).trans (if_pos q'), fun O q q' => (if_pos q).trans (if_neg q')⟩
  have w379032 : w049370 k μ := ⟨insert Θ (Finset.univ.image b ∪ Finset.univ.image z), fun O _ h => μ2 O (fun o => h _ (by simp)) ⟨z, fun i => h _ (by simp), by
    rw [w132479 w357546, map_one, one_pow, one_mul]
    exact (O.valuation_le_one_iff _).2 (h _ (by simp))⟩⟩
  have gb : ∀ o, b o * Θ ^ w ∈ w608293 D μ w := fun o => (((w988774 k K fg σ z D w357546).1 μ w).1 _).2 fun O w726233 π un => by
    by_cases q : ∀ o, b o ∈ O
    · by_cases q' : w588642 D O 1 Θ 1
      · have := (q'.pow w).smul (g' := b o) (γ' := 1) (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (q o))
        rw [mul_one] at this
        exact w661860 un (r := 0) (by rwa [pow_zero, mul_one]) (Nat.zero_le _)
      · rw [w552374 O q q']
        exact kl o O w726233 π un
    · rw [μ1 O q, ceilDiv_zero]
      exact w661860 un (kl o O w726233 π un) (Nat.sub_le _ _)
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have w277002 : b none ≠ 0 := (div_ne_zero_iff.1 (tb.1.ne_zero i₀)).2
  choose T T1 w074002 using w558204 σ w102785 fg
  obtain ⟨O, u, i, A, m, t₀, m0, w355724, nb, w878625, hμ, w068183, w326395⟩ := w996693 k K fg σ z D w357546 (Option σ) b μ w w (card σ + 1) T w379032 (fun O => by
      by_cases q : ∀ o, b o ∈ O
      · rw [if_pos q]; exact w310890 O q
      · rw [if_neg q]; exact μ1 O q) ⟨w579066, _, b none * Θ ^ w, tb, mul_ne_zero w277002 (pow_ne_zero _ w774703), by
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [mul_one]; exact gb none
      · rw [mul_right_comm, mul_div_cancel₀ _ w277002]; exact gb (some i)⟩ (by_contra fun q => tb.1.transcendental i₀ (mem_algebraicClosure_iff.1 (div_mem
        (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨some i₀, x⟩)) (mem_algebraicClosure_iff.2 (not_not.1 fun x => q ⟨none, x⟩))))) T1
  have ⟨w269440, un, ⟨w871664, E, w864189, _⟩, w925767, _⟩ := nb
  obtain ⟨w847787, ch⟩ := w683317 w676138 w357546 w864189
  obtain ⟨w726233, w736026, -, -, -, q⟩ := w102785 k K fg σ O u i w269440
  obtain ⟨S, _, _, φ, sj, lo, w220534, top⟩ := w074002 O u i w269440
  obtain ⟨w427920, w014643⟩ := q S φ (fun j => φ ⟨u j, w736026 j⟩) sj lo w220534 fun j => ⟨w736026 j, rfl⟩
  obtain ⟨Δ, w373924, -⟩ := (w676138 k S w427920 _ _ w014643).1
  obtain ⟨t, gt, v1⟩ : ∃ t, w141995 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ (card σ + 1)) t ∧ O.valuation (u i ^ m * t) = 1 :=
    ⟨t₀ / w707046 D u ^ m, fun U d π p => by rw [div_mul_eq_mul_div]; exact (ch U _ _ _).1 (w068183 U d π p), by
      rw [← mul_div_assoc, mul_comm, map_div₀, w326395, map_pow, div_self (pow_pos (w893465 w847787) m).ne']⟩
  have w674330 : ∀ U, (ht (Subtype.val : A → K) U)⁻¹ ≤ 1 := fun U => inv_le_one_of_one_le₀ (w017923 _ U)
  have ga : ∀ o : Option A, w141995 E μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    rw [mul_assoc]
    refine (gt U d π p).smul ((mul_le_mul' (show _ ≤ ht (Subtype.val : A → K) U from ?_) (pow_le_pow_right_of_le_one' (w674330 U) (show 2 ≤ card σ + 1 by omega))).trans_eq ?_)
    · cases o with
      | none => exact (map_one U.valuation).trans_le (w017923 _ U)
      | some a => exact w647261 (Subtype.val : A → K) U a
    · rw [pow_two, mul_inv_cancel_left₀ (w414510 _ U).ne']
  choose r1 r2 w080042 using fun o => w072485 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo w220534 w864189 w269440 un (fun j => ⟨w736026 j, rfl⟩) w373924 A μ _ m m0 nb w379032 hμ (ga o)
  obtain ⟨ν, w095620, w450665, w948310⟩ : ∃ ν : ValuationSubring K → ℕ, ν O = 0 ∧ (∀ U, μ U = 1 → ν U = 1) ∧ ∀ U ≠ O, μ U ≠ 1 → ν U = m + 1 :=
    ⟨fun U => if μ U = 1 then 1 else if U = O then 0 else m + 1, (if_neg (by omega)).trans (if_pos rfl), fun U q => if_pos q, fun U q q' => (if_neg q').trans (if_neg q)⟩
  have w520157 : ∀ U ≠ O, 0 < ν U := fun U q => (em (μ U = 1)).elim (fun x => (w450665 U x).ge) fun x => (w948310 U q x).symm ▸ m.succ_pos
  have rr := fun m g => (((w988774 k K fg σ u E w864189).1 ν m).1 g)
  obtain ⟨c1, c2, w915672, -⟩ := w141647 m0
  obtain ⟨w905775, -, w383179, -⟩ := w141647 m.succ_pos
  have w902116 : ∀ o : Option A, w141995 E ν m (fun _ => 1) (o.elim 1 Subtype.val * t) := fun o U d π p => by
    have := (ga o U d π p).mono (w674330 U)
    by_cases x : μ U = 1
    · rwa [w450665 U x, ← x]
    · rcases eq_or_ne U O with rfl | y
      · rwa [w095620, ← w355724]
      · rw [w948310 U y x, c2, ← w915672]
        exact (r1 o U y d).1 π p
  have g1 : w141995 E ν (m + 1) (fun _ => 1) (t * (u i)⁻¹) := fun U d π p => by
    rcases eq_or_ne U O with rfl | y
    · refine ⟨u, w736026, ?_⟩
      rw [w095620, ceilDiv_zero, Nat.sub_zero, w132479 w864189, map_one, one_pow, mul_one, map_mul, map_pow]
      refine (mul_le_mul' le_rfl (pow_le_pow_left' (un.2.2 π p.2.1) _)).trans_eq (Eq.trans ?_ v1)
      rw [← map_pow, ← map_mul, pow_succ', mul_assoc, inv_mul_cancel_left₀ un.1, mul_comm]
    have l : m - m ⌈/⌉ μ U ≤ m + 1 - (m + 1) ⌈/⌉ ν U ∧ m - m ⌈/⌉ ν U ≤ m + 1 - (m + 1) ⌈/⌉ ν U := by
      by_cases x : μ U = 1
      · rw [w450665 U x, x, c1, Nat.sub_self]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩
      · rw [w948310 U y x, w383179]
        exact ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    by_cases x : ∀ a ∈ A, a ∈ U
    · have := (w902116 none U d π p).mul ((r1 none U y d).2 x)
      rw [mul_one, mul_right_comm, Option.elim_none, one_mul] at this
      exact w661860 p this l.2
    · exact w661860 p (w319538 w676138 w824676 w102785 w864189 w871664 i d p x (gt U d π p)) l.1
  obtain ⟨β, eβ⟩ : ∃ β : Option A → S, ∀ o, β o = φ ⟨_, r2 o⟩ := ⟨_, fun _ => rfl⟩
  have w564077 : β none ≠ 0 := (eβ none).trans_ne ((w880434 lo _).2 ((congrArg (fun x => O.valuation (u i ^ m * x)) (one_mul t)).trans v1))
  have w704652 : ∀ o, β o ∈ w398963 φ (u i) E ν m := fun o => ⟨_, ⟨_, (rr _ _).2 (w902116 o), rfl⟩, (eβ o).symm⟩
  have w113818 : β none ∈ w398963 φ (u i) E ν (m + 1) := ⟨_, ⟨_, (rr _ _).2 g1, by
    have := un.1
    change u i ^ (m + 1) * (t * (u i)⁻¹) = u i ^ m * (1 * t)
    field_simp
    ring⟩, (eβ none).symm⟩
  have w553221 : ∀ o, w803620.w345036 Δ m (β o) := fun o => (eβ o).symm ▸ w080042 o
  have gen : ∀ X : Set S, range β ⊆ X → adjoin k {a | ∃ g ∈ X, ∃ g' ∈ X, a = g / g'} = ⊤ := fun X h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨_, h ⟨some ⟨a, w878625 ha⟩, rfl⟩, _, h ⟨none, rfl⟩, eq_div_of_mul_eq w564077 ?_⟩
    rw [eβ, eβ, ← map_mul]
    exact congrArg φ (Subtype.ext (show a.1 * (u i ^ m * (1 * t)) = u i ^ m * (a.1 * t) by ring)))))
  obtain ⟨w456038, w475049, -⟩ := w988774 k S w427920 _ _ Δ w373924
  obtain ⟨f1, f2⟩ := w475049 _ β m m0
  obtain ⟨n, w523663, n0, y, g, ty, w586492, hg⟩ := hp k S w427920 _ _ Δ w373924 (w841755 Δ m β) m w733864 False.elim (w735969 cs i) (fun U => Nat.one_pos.trans_le (le_max_left 1 _)) f1
    ((w456038 _ m).2.2.2 m0 ((Submodule.ne_bot_iff _).2 ⟨_, f2 w553221 none, w564077⟩)
      ⟨fun a => isAlgebraic_algebraMap (⟨a, (gen (w608293 Δ (w841755 Δ m β) m) (range_subset_iff.2 (f2 w553221))).ge mem_top⟩ : adjoin k _)⟩)
  obtain ⟨c, c0, a, hc⟩ := ext k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo w220534 w864189 w269440 un (fun j => ⟨w736026 j, rfl⟩) w373924 ν _ _ β (fun o : Option {j // j ≠ i} => g * o.elim 1 y) m m0 n n0 w733864 w095620
    (fun e => w564077 (congrFun e none)) (fun o => ⟨w704652 o, w553221 o⟩) (gen _ subset_rfl) ⟨_, w564077, w113818⟩ fun o => hg _ (by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨j, rfl⟩)
  obtain ⟨h, h0, hh⟩ := w620623 k K S σ _ O φ u i E (Equiv.refl _) _ Δ sj lo w220534 w864189 w269440 un (fun j => ⟨w736026 j, rfl⟩) w373924 ν y g c a m n n0 w733864 w095620 w520157 ty w586492 c0
    (fun j l => ⟨_, w564077, (Nat.le_one_iff_eq_zero_or_eq_one.1 l).elim (fun e => e ▸ w704652 none) fun e => e ▸ w113818⟩) fun J p q => hc J _ (w066715 g y J p q)
  rw [w735969 cs i] at hh
  obtain ⟨N, w240417⟩ : ∃ N, (d + 3) * n + 1 = N := ⟨_, rfl⟩
  rw [w240417] at hh
  have w314287 : 0 < N := w240417 ▸ Nat.succ_pos _
  have : ∀ j, ∃ (G : K) (x : O), w141995 E ν N (fun _ => 1) G ∧ u i ^ N * G = x ∧ φ x = h * if q : j = i then 1 else y ⟨j, q⟩ := fun j => by
    obtain ⟨x, ⟨G, a1, a2⟩, a3⟩ := hh (if q : j = i then 1 else y ⟨j, q⟩) (by
      split_ifs with q
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    exact ⟨G, x, (rr _ _).1 a1, a2, a3⟩
  choose G x w979360 G2 w792351 using this
  have x1 : φ (x i) = h := by rw [w792351, dif_pos rfl, mul_one]
  have w838305 := (w880434 lo _).1 (x1.trans_ne h0)
  have w010263 : (u i * (Θ / w707046 D u)) ^ N ≠ 0 := pow_ne_zero _ (mul_ne_zero un.1 (div_ne_zero w774703 w847787))
  have fa : ∀ j U, w927134 k U → ∀ π, w369767 U π → w588642 D U N (x j / (u i * (Θ / w707046 D u)) ^ N * Θ ^ N * π ^ (N - N ⌈/⌉ ν U)) 1 := fun j U d π p => (ch U _ _ _).2 (by
    convert w979360 j U d π p using 1
    have := un.1
    rw [← G2, mul_pow, div_pow]
    field_simp)
  refine ⟨N, w314287, by rw [← w240417]; nlinarith, fun j => x j / (u i * (Θ / w707046 D u)) ^ N, w933405 w357546.tb lo w220534 (i := i) ?_ ty.1 fun j => ?_, fun U d j l => ⟨fun π p => ?_, fun q => ?_⟩⟩
  · obtain ⟨o, q⟩ := not_forall.1 fun q => (w310890 O q).1.ne' w355724
    have := ((w840570 k K fg σ u E w864189 O w726233).2.1 u i _ _ _ w269440 un).1 ((ch O _ _ _).1 (v675756 un ((w141647 w579066).2.2.2 w w579066) (kl o O w726233 _ un) (not_le.1 ((O.valuation_le_one_iff _).not.2 q)).le))
    rw [w132479 w864189, map_one, pow_one, pow_one, mul_one] at this
    rw [map_div₀, w838305, one_lt_div₀ (w893465 w010263), map_pow, map_mul]
    exact pow_lt_one₀ zero_le ((mul_le_of_le_one_right' this).trans_lt un.2.1) w314287.ne'
  · have n1 : (x i : K) ≠ 0 := fun e => by simp [e] at w838305
    have e : x j / (u i * (Θ / w707046 D u)) ^ N / (x i / (u i * (Θ / w707046 D u)) ^ N) = x j / x i := div_div_div_cancel_right₀ w010263 _ _
    have q : (x j / x i : K) ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_div₀, w838305, div_one]; exact O.valuation_le_one _)
    refine ⟨e.symm ▸ q, mul_left_cancel₀ h0 ?_⟩
    have := w792351 j
    rw [dif_neg j.2] at this
    rw [← this, ← x1, ← map_mul]
    exact congrArg φ (Subtype.ext ((congrArg (x i * · : K → K) e).trans (mul_div_cancel₀ _ n1)))
  · exact w661860 p (fa j U d π p) (by rw [Pi.zero_apply, ceilDiv_zero]; exact Nat.sub_le _ _)
  · obtain ⟨π, p⟩ := w405995 d.1
    have := fa j U d π p
    rwa [w450665 U (μ2 U q (v675756 p ((w141647 w314287).2.2.2 _ (w520157 U fun e => (w310890 U q).1.ne' (e ▸ w355724))) this l)), (w141647 w314287).1, Nat.sub_self, pow_zero, mul_one] at this
end w258468.w329800.C
