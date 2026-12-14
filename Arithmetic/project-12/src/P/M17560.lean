import P.M02490
import P.M74002
import P.M83519
import P.M26318

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w179011 (q : ℝ) (n m : ℕ) (h : q * n = m) : v836415 q ^ n = (1 / 2) ^ m := by
  rw [v836415, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]

theorem w904669 : w956795.w725458 := by
  intro K F _ _ _ _ _ _ D a ζ B C X L i h2 hζ hD hC hS hM hB w860088 hN hR w436837 w039145 w875129 hcyc
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have w110550 : (algebraMap K F ζ) ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  have w951381 : ‖ζ‖ = 1 := by
    have e := congrArg norm hζ
    rw [norm_pow, norm_neg, norm_one] at e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by norm_num)).1 e
  have z0 : ζ ≠ 0 := fun z => by rw [z, norm_zero] at w951381; exact zero_ne_one w951381
  obtain ⟨p, q, ε, p0, q0, ε0, w399339, e0, e1, w694113⟩ : ∃ (p q : Fin 4) (ε : K), p ≠ 0 ∧ q ≠ 0 ∧ ε ≠ 0 ∧
      ‖ε‖ = 1 ∧ w376741.w002935 (algebraMap K F ζ) i a 0 = a 0 ∧
      w376741.w002935 (algebraMap K F ζ) i a 1 = algebraMap K F ε * a p ∧
      w376741.w002935 (algebraMap K F ζ) i a 3 = algebraMap K F ε * a q := by
    fin_cases i
    · exact ⟨1, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [w376741.w002935], by simp [w376741.w002935]⟩
    · exact ⟨2, 3, 1, by decide, by decide, one_ne_zero, norm_one, rfl, by simp [w376741.w002935], by simp [w376741.w002935]⟩
    · exact ⟨3, 1, ζ, by decide, by decide, z0, w951381, rfl, by simp [w376741.w002935], by simp [w376741.w002935]⟩
  set b := w376741.w002935 (algebraMap K F ζ) i a with hb
  have w582664 : w376741.w897359 D b := by
    have h := (w436837 K F D (C.S C.root).w579066 (C.S C.root).δ0 a (algebraMap K F ζ) (by simpa using (C.S C.root).small)
      (C.S C.root).w121116 w110550 hS (i, false)).1
    simpa [w376741.v157470, w376741.v992182] using h
  have w464246 : ∀ j, a j ≠ 0 := hS.ne
  have w944945 : algebraMap K F ε ≠ 0 := (map_ne_zero _).2 ε0
  have w052404 : b 1 / b 3 = a p * (a q)⁻¹ := by rw [e1, w694113, mul_div_mul_left _ _ w944945, div_eq_mul_inv]
  obtain ⟨u, hu, hu0⟩ := w205218.w067699 hD (w582664.ne 3) (w582664.w727026 0 3 (by decide))
  have w127435 : ∀ (v : Valuation F Γ) j, v (a j) ≠ 0 := fun v j => (Valuation.ne_zero_iff v).2 (w464246 j)
  have w036358 : u (algebraMap K F ε) = 1 := w205218.w715938 hu ε0
  have w722378 : u (a 0) < u (a q) := by
    have h := w419763 hu0 ((Valuation.ne_zero_iff u).2 (w582664.ne 3))
    rw [← map_mul, div_mul_cancel₀ _ (w582664.ne 3), one_mul, e0, w694113, map_mul, w036358, one_mul] at h
    exact h
  have hq : u (a q) = n746359 u a := (max_eq_right w722378.le).symm.trans (hM u hu 0 q q0.symm)
  have hp : u (a p) = n746359 u a := by
    have h := hM u hu 0 p p0.symm
    rcases le_total (u (a 0)) (u (a p)) with z | z
    · rwa [max_eq_right z] at h
    · rw [max_eq_left z] at h; exact absurd (h.trans hq.symm) w722378.ne
  have w929207 : u (a p * (a q)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hp, ← hq, mul_inv_cancel₀ (w127435 u q)]
  have w539835 : u (a 0) < u (a p) := hp ▸ hq ▸ w722378
  have w261623 : ∀ j, u (a 0) < u (a j) → 1 < u (a j * (a 0)⁻¹) := fun j h => by
    have := w419763 h (inv_ne_zero (w127435 u 0))
    rwa [mul_inv_cancel₀ (w127435 u 0), ← map_inv₀, ← map_mul] at this
  obtain ⟨c, huc⟩ := w205218.w674535 hC hu (div_ne_zero (w582664.ne 0) (w582664.ne 3)) hu0 w929207.le
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, w929207] at huc
    exact lt_irrefl _ huc
  have w108594 : ∀ j, a j ∈ B := fun j => hB ⟨j, j, Or.inl rfl⟩
  obtain ⟨x, d, w062960⟩ := w860088.marks u hu (by
    rcases lt_or_ge (u (a 0)) 1 with z | z
    · exact ⟨a 0, w108594 0, (w205218.w296459 hu (w464246 0) z).ne'⟩
    · exact ⟨a q, w108594 q, (w205218.w269283 hu (w464246 q) (z.trans_lt w722378)).ne⟩)
  set w := (C.S x).w d with hw
  have ha : ∀ j, a j ∈ w376741.w083519 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j => by
    first
    | exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_ofFn.2 ⟨j, rfl⟩)))
    | simp [w376741.w083519]
  have mem : ∀ j k, a j * (a k)⁻¹ ∈ w376741.w982453 D ((C.S x).δ d) a (algebraMap K F ζ) := fun j k =>
    w205218.w107153 (by norm_num) (ha j) (ha k)
  have w127315 : w (a p * (a q)⁻¹) = w (algebraMap K F c) := (w062960.1 _ (mem p q)).2 c c0 huc
  have w021575 : ∀ j, u (a 0) < u (a j) → w (a 0) < w (a j) := fun j h => by
    have h1 : 1 < w (a j * (a 0)⁻¹) := lt_of_not_ge fun z => (not_le.2 (w261623 j h)) ((w062960.1 _ (mem j 0)).1 z)
    have := w419763 h1 (w127435 w 0)
    rwa [one_mul, map_mul, map_inv₀, inv_mul_cancel_right₀ (w127435 w 0)] at this
  have w039044 : w (algebraMap K F ε) = 1 := by
    rw [hw, w247267 (C.S x) d ((C.S x).const d ε)]
    refine le_antisymm ?_ ?_
    · simpa using ((hN x) ε 1).2 (by rw [w399339, norm_one])
    · simpa using ((hN x) 1 ε).2 (by rw [w399339, norm_one])
  have w254759 : w (b 0) < w (b 1) := by rw [e0, e1, map_mul, w039044, one_mul]; exact w021575 p w539835
  have w214862 : w (b 0) < w (b 3) := by rw [e0, w694113, map_mul, w039044, one_mul]; exact w021575 q w722378
  have w187560 : w 2 = (C.S x).w579066 2 := by
    rw [hw]; exact w247267 (C.S x) d (by have h := (C.S x).const d 2; rwa [map_ofNat] at h)
  have w258490 : w 2 < 1 := by rw [w187560]; simpa using (C.S x).small
  have w512847 : w376741.v238800 D w ((C.S x).δ d) b X := ((w875129 x).1.2.2.2 d).1
  have hL : w 2 * w376741.v688224 D w b ^ 2 ≤ X := by rw [w187560, hw, (w875129 x).2.2.1 d]; exact hcyc x
  obtain ⟨f1, f2⟩ := w609637 w258490 w582664 w254759 w214862 w512847 hL
  have w174146 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w582664.ne 3)
  have w313554 : w (b 1) = w (algebraMap K F c) * w (b 3) := by
    rw [← w127315, e1, w694113, map_mul, map_mul, map_mul, w039044, one_mul, one_mul, map_inv₀, inv_mul_cancel_right₀ (w127435 w q)]
  have w350398 : w (algebraMap K F c) < 1 := w116393 (by rw [one_mul, ← w313554]; exact f1)
  have w620071 : w 2 ≤ w (algebraMap K F c) ^ 4 := by
    refine w984710 (c := w (b 3) ^ 4) ?_ (pow_ne_zero 4 w174146)
    calc w (b 3) ^ 4 * w 2 = w 2 * w (b 3) ^ 4 := mul_comm _ _
      _ ≤ w (b 1) ^ 4 := f2
      _ = w (b 3) ^ 4 * w (algebraMap K F c) ^ 4 := by rw [w313554, mul_pow, mul_comm]
  have wι : w (algebraMap K F c) = (C.S x).w579066 (algebraMap K F c) := by
    rw [hw]; exact w247267 (C.S x) d ((C.S x).const d c)
  have w416852 : ‖c‖ < 1 := by
    by_contra z
    push_neg at z
    have := ((hN x) 1 c).2 (by rwa [norm_one])
    simp only [map_one] at this
    rw [← wι] at this
    exact (lt_irrefl _ (w350398.trans_le this))
  have w589095 : ‖(2 : K)‖ ≤ ‖c ^ 4‖ := ((hN x) 2 (c ^ 4)).1 (by
    rw [map_ofNat, ← w187560, map_pow, map_pow, ← wι]; exact w620071)
  rw [h2, norm_pow] at w589095
  have w051157 : v836415 (1 / 4) ^ 4 = 1 / 2 := by rw [w179011 (1 / 4) 4 1 (by norm_num), pow_one]
  refine ⟨u, c, hu, hu0, by show u (b 1 / b 3 - algebraMap K F c) < 1; rw [w052404]; exact huc, le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg c) (w051157 ▸ w589095),
    w416852.le⟩

end w439130.w208215
