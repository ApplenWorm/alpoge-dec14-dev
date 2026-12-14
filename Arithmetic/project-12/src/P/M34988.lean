import P.M43224

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789 w208215

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : v895175 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure w613122 : Prop where
  pt : w300491 E u θ η S.w579066 1
  hz : S.w579066 (1 ^ 7 * w065886 E u θ) ≤ S.w579066 8
  fr : ∀ d, w702175 (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.w579066.valuationSubring
  hH : ∀ d, S.w579066 (v489398 E (S.δ d) (q d) (v387176 u 0) (v387176 u 1)) < 1 ∧ S.w579066 (v489398 E (S.δ d) (q d) (v387176 u 1) (v387176 u 2)) < 1
  w130284 : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.w579066 (u j / u i - ι c) < 1
omit [CharZero F] in
theorem w772333 {x : F} (h : S.w579066 x = 1) : w398963 S x⁻¹ * w398963 S x = 1 := by
  rw [← w485818 (w786551 h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, w499298]
omit [CharZero F] in
theorem w486191 (hu : ∀ i, u i ≠ 0) : ∀ m, v387176 u 0 * v387176 u 1 * v387176 u 2 =
    v387176 (v324100 m u) 0 * v387176 (v324100 m u) 1 * v387176 (v324100 m u) 2 * v387176 u (v324100 m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine v715385 ?_ ?_ ?_ ?_ <;> simp only [v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v387176, id] <;> field_simp
namespace w613122
variable (h : w613122 E S u θ η q)
include h
omit [CharZero F] in
theorem w225942 (i : Fin 4) (hi : i ≠ 3) : w398963 S (θ i - θ 3) ∈ w220534 S := by
  obtain ⟨c, e⟩ := h.w130284 i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem w731638 : w398963 S (v387176 u 3) = 1 := by
  rw [v387176, neg_div, div_self (h.pt.ne 3), ← zero_sub, w016643 (zero_mem _) (one_mem _), w832098, w499298]
  c2 (w399479 (S := S)), (w399479 (S := S))
omit [CharZero F] in
theorem w977481 {z : w533961 S} (w337609 : ∀ i, i ≠ 3 → w398963 S (θ i - θ 3) ≠ 0 ∧ w398963 S (v387176 u i) = 1 + w398963 S (θ i - θ 3) * z) :
    z ∉ w220534 S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (v241572 h.pt).1
  have c : ∀ i, w398963 S (v387176 u i) ∈ w220534 S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.w731638]; exact one_mem _
    · rw [(w337609 i hi).2]; exact add_mem (one_mem _) (mul_mem (h.w225942 i hi) hz)
  obtain ⟨k, w456038, w475049⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (w772333 (u1 i)), ← w485818 (u1 j).le (w786551 (u1 i))] at w475049
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = v387176 u j * (v387176 u i)⁻¹ by simp only [v387176]; field_simp]
  exact (w625997 (v908994 (u1 j).le (w786551 (u1 i))) w456038).1 w475049.symm
theorem w141433 {Y : Γ} (d : S.Dir) (h2 : S.w579066 2 ≤ Y) (hL : S.w579066 (w829584 E u θ η (S.δ d)) ≤ Y) :
    S.w579066 (w617383 E u θ η (S.δ d) 1) ≤ Y ∧ S.w579066 (w459300 E u θ η (S.δ d) - w829584 E u θ η (S.δ d)) < Y := by
  have a : S.w579066 (w617383 E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : w617383 E u θ η (S.δ d) 1 ≠ 0 := S.w579066.ne_zero_iff.1 p.ne'
    have w942729 : ∀ {x}, S.w579066 x ≤ Y → S.w579066 (x * (w617383 E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, w337609⟩ := v532100 h.pt
    have := w836529 (k := fun i => ι (k i)) (w963354 S d) (w401177 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 w337609 (w942729 h2).le
      (w942729 hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [w735626 (w942729 h2), w735626 (w942729 hL), mul_inv_cancel₀ n, w499298] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.w977481 w337609 (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (w337609 0 (by decide)).1
      (w337609 1 (by decide)).1) (w337609 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := w765576 (η := η) (w401177 S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.w579066.map_add_le ((w741303 hr e).trans h2) ((w741303 ((v241572 h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.v799560, mul_one] at b
  obtain ⟨g, hg, eg⟩ := w377413 h.pt.w605533
  refine ⟨a, (w741303 (y := 2 * w617383 E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.w064955 h.hz).le hg) h.pt.w550863)
    (by rw [w459300]; linear_combination w902096 E u * w617383 E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.w579066.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem w403562 (d : S.Dir) : S.w d (w153466 E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, w780697⟩ := v241572 h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (v387176 u i) / v387176 u i ^ 2) ≤ 1 ∧ w215611 E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.w130284 i
    refine ⟨?_, (w305471 S d (((w780697 i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.tow063846.w586492 i))) 2)]
      exact (h.fr d).bound _
    · rw [e, w044847, ← e]; exact (h.pt.un i 3 hi).le
  have H := w871275 S d w291038 (h.hH d).1
  rw [v489398, h.pt.tow063846.w330596, h.pt.tow063846.w330596] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, w560602⟩ := a 1 (by decide)
  have := h.pt.tow063846.w586492 0; have := h.pt.tow063846.w586492 1
  refine w741303 (r := w559789.w403562 E (S.δ d) (v387176 u 0) (v387176 u 1)) (w681868 ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem w560602 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 w560602))))) ?_
  simp only [w153466, w559789.w403562, symbol, h.pt.tow063846.w349106]
  field_simp
theorem exit (cm : w505239 S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.w579066.valuationSubring) (hL : L ∈ S.w579066.valuationSubring)
    (h0 : S.w579066 (2 * ι y) = 1 ∨ S.w579066 L = 1) (hl : ∀ d, S.w579066 (w829584 E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (v387176 u i) = 1) → S.w d L ≤ 1 ∧ S.w d (w617383 E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4) ≤ S.w d (v387176 u j) ^ 4) :
    ∃ d i, S.w d (v387176 u i) < 1 ∧ (∀ j, S.w d (v387176 u j) ≤ 1) ∧ 1 ≤ S.w d (v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4) := by
  obtain ⟨u1, w780697⟩ := v241572 h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, w337609⟩ := v532100 h.pt
  have two := w399479 (S := S)
  have w586492 : v387176 u 0 ∈ S.w579066.valuationSubring := (u1 0).le
  have g1 : v387176 u 1 ∈ S.w579066.valuationSubring := (u1 1).le
  have g2 : v387176 u 2 ∈ S.w579066.valuationSubring := (u1 2).le
  have w382319 : v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4 ∈ S.w579066.valuationSubring := by vr
  have w806244 : ∀ d i, val d (w398963 S (v387176 u i)) = S.w d (v387176 u i) := fun d i => w572552 d (u1 i)
  have c0 : w398963 S (θ 0 - θ 3) ∈ (tow265480 cm).C := h.w225942 0 (by decide)
  have c1 : w398963 S (θ 1 - θ 3) ∈ (tow265480 cm).C := h.w225942 1 (by decide)
  have w915672 : w398963 S (θ 2 - θ 3) ∈ (tow265480 cm).C := h.w225942 2 (by decide)
  have w093081 : w398963 S (2 * ι y) ∈ (tow265480 cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have w292559 : ∀ i, w398963 S (ι (k i)) ∈ (tow265480 cm).C := fun i => by
    by_cases c : S.w579066 (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [w398963, dif_neg c]; exact zero_mem _]
  have w721260 : ∀ d j, S.w d (v387176 u j) ≤ max 1 (val d z) := fun d j => by
    rw [← w806244]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.w731638, map_one]; exact le_max_left _ _
    · have c : w398963 S (θ j - θ 3) ∈ (tow265480 cm).C := h.w225942 j hj
      rw [(w337609 j hj).2, ← pow_one (max _ _)]
      exact (show (tow265480 cm).H z 1 (1 + w398963 S (θ j - θ 3) * z) by hh) d
  have w717726 : w398963 S (w902096 E u)⁻¹ * (w398963 S (θ 0 - θ 3) * w398963 S (θ 1 - θ 3) * w398963 S (θ 2 - θ 3)) = 1 := by
    have w802905 : w215611 E u 1 3 ∈ S.w579066.valuationSubring := h.pt.v799560.le
    have w538570 : w215611 E u 2 3 ∈ S.w579066.valuationSubring := h.pt.w747348.le
    have w078915 : w902096 E u ∈ S.w579066.valuationSubring := (h.pt.w064955 h.hz).le
    have a := w735626 ((h.pt.w229605 h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [w609534, w016643, w960845, w000152, w139402, w832098, w499298] at a
    rw [(w780697 1 (by decide)).2.2, (w780697 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, w772333 (h.pt.w064955 h.hz) + w398963 S (w902096 E u)⁻¹ * a
  have w074350 := right_ne_zero_of_mul (w717726.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, w747348, w583709⟩ := w656587 (G := tow265480 cm) (P := w398963 S (v387176 u 0 * v387176 u 1 * v387176 u 2 * L ^ 4))
    (t := ![w398963 S (θ 0 - θ 3), w398963 S (θ 1 - θ 3), w398963 S (θ 2 - θ 3)]) (h.w977481 w337609)
    (three ⟨c0, (w337609 0 (by decide)).1⟩ ⟨c1, (w337609 1 (by decide)).1⟩ ⟨w915672, (w337609 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem w093081 (mul_mem (mul_mem c0 c1) w915672)) (add_mem (add_mem (w292559 0) (w292559 1)) (w292559 2))) 4)
    (mul_mem (pow_mem w093081 2) (pow_mem (mul_mem (mul_mem c0 c1) w915672) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((w647833 d w382319).trans hj).trans (pow_le_pow_left' (w721260 d j) 4))
    (by
      by_cases c : w398963 S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((w360410 w382319).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((w360410 h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 w074350)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have w456038 : ∀ {x}, x ∈ (tow265480 cm).C → x ∈ (val d).valuationSubring := fun c => (tow265480 cm).const d _ c
      have un : ∀ i, S.w d (v387176 u i) = 1 := fun i => by
        rw [← w806244]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.w731638, map_one]
        · rw [(w337609 i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (w456038 (h.w225942 i hi))
      have w475049 : ∀ {x}, S.w d x ≤ 1 → w398963 S x ∈ (val d).valuationSubring := fun c => (w647833 d (w692547 S d w291038 c)).trans c
      have w174256 := S.w579066.map_add_le (hl d).le hL
      rw [sub_add_cancel] at w174256
      have sc := w836529 (k := fun i => ι (k i)) (w963354 S d) (w401177 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 w337609 h2 w174256
        (w692547 S d w291038 (hA d un).2)
      rw [(w625997 w174256 hL).2 (hl d)] at sc
      have m1 := w475049 (hA d un).1
      have w066881 := w475049 (hA d un).2
      have w894543 := w475049 (x := q d (v387176 u 1) * (v387176 u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (w786551 (un 1)) 2))
      have w258653 := w456038 c1; have w743280 := w456038 w915672; have w399601 := w456038 w093081
      have w605206 := w456038 (w292559 0); have w844132 := w456038 (w292559 1); have w475316 := w456038 (w292559 2)
      have w646542 : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (w337609 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, w960845 (by vr) (by vr), w960845 (by vr) g2, w960845 w586492 g1, w000152 hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(w337609 0 (by decide)).2, (w337609 1 (by decide)).2, (w337609 2 (by decide)).2] at sc ⊢
      rw [e0] at sc w717726 ⊢
      generalize w398963 S (θ 1 - θ 3) = t1, w398963 S (θ 2 - θ 3) = t2, w398963 S L = l, w398963 S (2 * ι y) = e, w398963 S (ι (k 0)) = w450000,
        w398963 S (ι (k 1)) = k1', w398963 S (ι (k 2)) = w119288, w398963 S (w617383 E u θ η (S.δ d) 1 * ι y) = x,
        w398963 S (q d (v387176 u 1) * (v387176 u 1)⁻¹ ^ 2) = n, w398963 S (w902096 E u)⁻¹ = m at sc w717726 m1 w066881 w894543 w258653 w743280 w399601 w605206 w844132 w475316 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (w450000 * (t1 + t2) + k1' * t1 + w119288 * t2) ^ 2)) := ⟨_, rfl⟩
      have w296388 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (w450000 + k1' + w119288)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * w717726)
      have w635820 : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (w450000 + k1' + w119288) = a at s1 w635820 ⊢
      exact w741303 (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, w462446⟩ : ∃ j, j ≠ 3 ∧ val d (1 + w398963 S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, w747348⟩, ⟨1, by decide, w747348⟩, ⟨2, by decide, w747348⟩]
  have w617143 := (val d).map_sub_le w462446.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (w398963 S (θ j - θ 3)) = 1 from
    w265480.v791575 (G := tow265480 cm) (h.w225942 j hj) (w337609 j hj).1 d, one_mul] at w617143
  rw [← (w337609 j hj).2, w806244] at w462446
  exact ⟨d, j, w462446, fun j => (w721260 d j).trans (max_le le_rfl w617143), w583709.ge.trans (w647833 d w382319)⟩
end w613122

end w439130.w165290
