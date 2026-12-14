import P.M87680

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554
open Classical

namespace w223344

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

lemma w968866 (x : Γ) (hx : x ≠ 0) : x = mk (w553964 x) (-w875373 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, w553964, w875373]

lemma w557184 (r r' : ℝ) (n n' : ℤ) : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

lemma v935861 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

lemma v044283 : mk 0 0 = 1 := rfl

lemma v157865 (x : Γ) (hx : x ≠ 0) (h1 : w553964 x = 0) (h2 : w875373 x = 0) : x = 1 := by
  rw [w968866 x hx, h1, h2]; rfl

lemma w478010 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (a ^ 2) ≤ m)
    (hb : w (b ^ 2) ≤ m) : w ((a + b) ^ 2) ≤ m := by
  rw [map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) hb
  · exact le_trans (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) ha

lemma w986281 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h

structure w062698 (F : Type) where
  A : F
  B : F
  C : F

section
variable {F : Type} [Field F] (t : F)

def val (x : w062698 F) : F := x.A ^ 2 + t * x.B ^ 2 + 2 * x.C
def v274435 (x y : w062698 F) : w062698 F := ⟨x.A * y.A + t * x.B * y.B, x.A * y.B + y.A * x.B,
  -(2 * (t * x.A * y.A * x.B * y.B)) + x.C * (y.A ^ 2 + t * y.B ^ 2) + y.C * (x.A ^ 2 + t * x.B ^ 2)
    + 2 * (x.C * y.C)⟩
def w490915 (x y : w062698 F) : w062698 F := ⟨x.A + y.A, x.B + y.B, x.C + y.C - x.A * y.A - t * x.B * y.B⟩
def Le (w : Valuation F Γ) (x : w062698 F) (m : Γ) : Prop :=
  w (x.A ^ 2) ≤ m ∧ w (t * x.B ^ 2) ≤ m ∧ w x.C ≤ m

lemma v939105 (x y : w062698 F) : val t (v274435 t x y) = val t x * val t y := by
  unfold val v274435; ring
lemma v854966 (x y : w062698 F) : val t (w490915 t x y) = val t x + val t y := by
  unfold val w490915; ring

variable {t}

lemma w011665 (w : Valuation F Γ) (a b : F) : w ((a * b) ^ 2) = w (a ^ 2) * w (b ^ 2) := by
  rw [mul_pow, map_mul]

lemma w303209 (w : Valuation F Γ) (a b : F) (m : Γ) (ha : w (t * a ^ 2) ≤ m)
    (hb : w (t * b ^ 2) ≤ m) : w (t * (a + b) ^ 2) ≤ m := by
  rw [map_mul, map_pow] at *
  rcases le_total (w a) (w b) with h | h
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le h le_rfl)) 2) _) hb
  · exact le_trans (mul_le_mul_right
      (pow_le_pow_left' (le_trans (w.map_add a b) (max_le le_rfl h)) 2) _) ha

lemma v908994 (w : Valuation F Γ) (h2 : w 2 ≤ 1) (x y : w062698 F) (m n : Γ) (hx : Le t w x m)
    (hy : Le t w y n) : Le t w (v274435 t x y) (m * n) := by
  obtain ⟨xa, w698452, w972207⟩ := hx
  obtain ⟨w680947, yb, w281531⟩ := hy
  have e1 : w ((x.A * y.A) ^ 2) ≤ m * n := by rw [w011665]; exact mul_le_mul' xa w680947
  have e2 : w ((t * x.B * y.B) ^ 2) ≤ m * n := by
    have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' w698452 yb
  have w694113 : w (t * (x.A * y.B) ^ 2) ≤ m * n := by
    have : t * (x.A * y.B) ^ 2 = x.A ^ 2 * (t * y.B ^ 2) := by ring
    rw [this, map_mul]; exact mul_le_mul' xa yb
  have w033666 : w (t * (y.A * x.B) ^ 2) ≤ m * n := by
    have : t * (y.A * x.B) ^ 2 = (t * x.B ^ 2) * y.A ^ 2 := by ring
    rw [this, map_mul]; exact mul_le_mul' w698452 w680947
  have w574061 : w (t * x.A * y.A * x.B * y.B) ≤ m * n := by
    have h : w (t * x.A * y.A * x.B * y.B) ^ 2 ≤ (m * n) ^ 2 := by
      have : (t * x.A * y.A * x.B * y.B) ^ 2 =
          x.A ^ 2 * (t * x.B ^ 2) * (y.A ^ 2 * (t * y.B ^ 2)) := by
        ring
      rw [← map_pow, this, Valuation.map_mul w (x.A ^ 2 * (t * x.B ^ 2)),
        Valuation.map_mul w (x.A ^ 2),
        Valuation.map_mul w (y.A ^ 2), mul_pow, sq m, sq n]
      exact mul_le_mul' (mul_le_mul' xa w698452) (mul_le_mul' w680947 yb)
    exact w986281 h
  have two : ∀ e : F, w (2 * e) ≤ w e := fun e => by
    rw [map_mul]; exact mul_le_of_le_one_left' h2
  refine ⟨w478010 w _ _ _ e1 e2, w303209 w _ _ _ w694113 w033666, ?_⟩
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [Valuation.map_neg]; exact le_trans (two _) w574061
  · rw [map_mul]; exact mul_le_mul' w972207 (w.map_add_le w680947 yb)
  · rw [map_mul, mul_comm m n]; exact mul_le_mul' w281531 (w.map_add_le xa w698452)
  · exact le_trans (two _) (by rw [map_mul]; exact mul_le_mul' w972207 w281531)

lemma v637389 (w : Valuation F Γ) (_h2 : w 2 ≤ 1) (x y : w062698 F) (m : Γ) (hx : Le t w x m)
    (hy : Le t w y m) : Le t w (w490915 t x y) m := by
  obtain ⟨xa, w698452, w972207⟩ := hx
  obtain ⟨w680947, yb, w281531⟩ := hy
  refine ⟨w478010 w _ _ _ xa w680947, w303209 w _ _ _ w698452 yb, ?_⟩
  have hA : w (x.A * y.A) ≤ m := by
    have h : w (x.A * y.A) ^ 2 ≤ m ^ 2 := by
      rw [← map_pow, mul_pow, Valuation.map_mul w (x.A ^ 2), sq m]; exact mul_le_mul' xa w680947
    exact w986281 h
  have hB : w (t * x.B * y.B) ≤ m := by
    have h : w (t * x.B * y.B) ^ 2 ≤ m ^ 2 := by
      have : (t * x.B * y.B) ^ 2 = (t * x.B ^ 2) * (t * y.B ^ 2) := by ring
      rw [← map_pow, this, Valuation.map_mul w (t * x.B ^ 2), sq m]; exact mul_le_mul' w698452 yb
    exact w986281 h
  show w (x.C + y.C - x.A * y.A - t * x.B * y.B) ≤ m
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine w.map_add_le (w.map_add_le (w.map_add_le w972207 w281531) ?_) ?_
  · rw [Valuation.map_neg]; exact hA
  · rw [Valuation.map_neg]; exact hB

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : v930451 D z c)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

lemma w419678 (a ρ s : K) (hs : s ≠ 0) : H.v a ρ (ι s) = mk (Real.log ‖s‖) 0 := by
  have h0 : H.v a ρ (ι s) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs
  rw [w968866 _ h0, H.norm, H.real, neg_zero]

lemma w578351 (a ρ s s' : K) (h : ‖s‖ ≤ ‖s'‖) : H.v a ρ (ι s) ≤ H.v a ρ (ι s') := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  have hs' : s' ≠ 0 := by
    intro h'; rw [h', norm_zero] at h; exact hs (norm_le_zero_iff.mp h)
  rw [w419678 H a ρ s hs, w419678 H a ρ s' hs', w557184]
  rcases (Real.log_le_log (norm_pos_iff.mpr hs) h).lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

lemma w354568 (a ρ s s' : K) (h : ‖s‖ < ‖s'‖) : H.v a ρ (ι s) < H.v a ρ (ι s') := by
  have hs' : s' ≠ 0 := by
    rintro rfl; rw [norm_zero] at h; exact absurd h (not_lt.mpr (norm_nonneg s))
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]
    have w713276 : H.v a ρ (ι s') ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K F)).mpr hs')
    exact zero_lt_iff.mpr w713276
  rw [w419678 H a ρ s hs, w419678 H a ρ s' hs']
  apply lt_of_not_ge
  rw [w557184]
  have := Real.log_lt_log (norm_pos_iff.mpr hs) h
  rintro (h1 | ⟨h1, -⟩) <;> linarith

lemma w583718 (a ρ s : K) (h : ‖s‖ ≤ 1) : H.v a ρ (ι s) ≤ 1 := by
  simpa using w578351 H a ρ s 1 (by simpa using h)

lemma w255510 (a ρ s : K) (h : ‖s‖ < 1) : H.v a ρ (ι s) < 1 := by
  simpa using w354568 H a ρ s 1 (by simpa using h)

lemma w781573 (a ρ s : K) (h : ‖s‖ = 1) : H.v a ρ (ι s) = 1 := by
  have hs : s ≠ 0 := by rintro rfl; simp at h
  rw [w419678 H a ρ s hs, h, Real.log_one, v044283]

lemma w673608 (a ρ : K) (hA : w668408 c a ρ) : H.v a ρ ((z - ι a) / ι ρ) = 1 := by
  have := H.w290733 a ρ hA Polynomial.X
  rwa [Polynomial.aeval_X, Polynomial.support_X (R := PadicAlgCl p), Finset.sup_singleton,
    Polynomial.coeff_X_one,
    map_one, map_one] at this

lemma w113621 (a ρ : K) (hA : w668408 c a ρ) : H.v a ρ (z - ι a) = H.v a ρ (ι ρ) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  rw [← mul_div_cancel₀ (z - ι a) hρ, map_mul, w673608 H a ρ hA, mul_one]

lemma w472255 (a ρ r : K) (hA : w668408 c a ρ) :
    H.v a ρ (ι (a - r)) ≤ H.v a ρ (z - ι r) ∧ H.v a ρ (ι ρ) ≤ H.v a ρ (z - ι r) := by
  have hρ : (ι ρ) ≠ 0 := (map_ne_zero _).mpr hA.2.1
  set P : Polynomial K := Polynomial.C ρ * Polynomial.X + Polynomial.C (a - r) with w799076
  have hP : Polynomial.aeval ((z - ι a) / ι ρ) P = z - ι r := by
    simp only [w799076, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_sub]
    rw [mul_div_cancel₀ _ hρ]; ring
  have hg := H.w290733 a ρ hA P
  rw [hP] at hg
  have c0 : P.coeff 0 = a - r := by simp [w799076]
  have c1 : P.coeff 1 = ρ := by simp [w799076]
  constructor
  · by_cases h0 : a - r = 0
    · rw [h0, map_zero, map_zero]; exact zero_le
    have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c0]; exact h0))
    rw [hg]; simp only [c0] at this; exact this
  · have := Finset.le_sup (f := fun n => H.v a ρ (ι (P.coeff n)))
      ((Polynomial.mem_support_iff (p := P)).mpr (by rw [c1]; exact hA.2.1))
    rw [hg]; simp only [c1] at this; exact this

lemma w557438 (b : K) (hb : w231743 c b) (s : K) (hs : s ≠ 0) : H.u b (ι s) = 1 :=
  v157865 _ (by rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).mpr hs)
    ((H.place b hb).1.1 _) ((H.place b hb).1.2 s)

lemma w438571 (b : K) (hb : w231743 c b) (s : K) : H.u b (ι s) ≤ 1 := by
  by_cases hs : s = 0
  · rw [hs, map_zero, map_zero]; exact zero_le
  · exact (w557438 H b hb s hs).le

lemma w802239 : w875373 (0 : Γ) = 0 := by simp [w875373]

lemma w562085 (b : K) (hb : w231743 c b) : H.u b (z - ι b) = mk 0 (-1) := by
  have h1 := (H.place b hb).2
  have h0 : H.u b (z - ι b) ≠ 0 := by
    intro h; rw [h, w802239] at h1; exact absurd h1 (by norm_num)
  rw [w968866 _ h0, (H.place b hb).1.1, h1]

lemma w281673 (b : K) (hb : w231743 c b) : H.u b (z - ι b) < 1 := by
  rw [w562085 H b hb, ← v044283]
  apply lt_of_not_ge
  rw [w557184]
  rintro (h | ⟨-, h⟩) <;> norm_num at h

lemma w730811 (b : K) (hb : w231743 c b) : H.u b z ≤ 1 := by
  have := (H.u b).map_add_le (w281673 H b hb).le (w438571 H b hb b)
  rwa [sub_add_cancel] at this

lemma w184340 (b : K) (hb : w231743 c b) (r : K) (hr : r ≠ b) : H.u b (z - ι r) = 1 := by
  have : z - ι r = (z - ι b) + ι (b - r) := by rw [map_sub]; ring
  rw [this, (H.u b).map_add_eq_of_lt_right, w557438 H b hb _ (sub_ne_zero.mpr hr.symm)]
  rw [w557438 H b hb _ (sub_ne_zero.mpr hr.symm)]
  exact w281673 H b hb

lemma w846905 (b : K) (hb : w231743 c b) (B : F) (h : H.u b ((z - ι b) * B ^ 2) ≤ 1) : H.u b B ≤ 1 := by
  by_cases hB : B = 0
  · rw [hB, map_zero]; exact zero_le
  have h0 : H.u b B ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hB
  rw [map_mul, map_pow, w562085 H b hb, w968866 _ h0, (H.place b hb).1.1, sq, v935861, v935861,
    ← v044283, w557184] at h
  rw [w968866 _ h0, (H.place b hb).1.1, ← v044283, w557184]
  rcases h with h | ⟨-, h⟩
  · norm_num at h
  · right; constructor
    · rfl
    · omega


lemma w221982 : ‖(2 : K)‖ ≤ 1 := by
  have := IsUltrametricDist.norm_natCast_le_one K 2
  simpa using this

lemma w024070 (a ρ : K) : H.v a ρ 2 ≤ 1 := by
  have := w583718 H a ρ 2 w221982
  rwa [map_ofNat] at this

lemma w761764 (b : K) (hb : w231743 c b) : H.u b 2 ≤ 1 := by
  have := w438571 H b hb 2
  rwa [map_ofNat] at this

def w663547 (h : F) : w062698 F := ⟨h, 0, 0⟩

lemma w344238 (t h : F) : val t (w663547 h) = h ^ 2 := by simp [val, w663547]

lemma w481057 (t : F) (w : Valuation F Γ) (h : F) : Le t w (w663547 h) (w (h ^ 2)) := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp [w663547]

def w767388 (a : K) (w757149 : Set K) (y : F) : Prop := ∃ x : w062698 F, val (z - ι a) x = y ∧
  (∀ ρ, w668408 c a ρ → Le (z - ι a) (H.v a ρ) x (H.v a ρ y)) ∧
  (w231743 c a → Le (z - ι a) (H.u a) x (H.u a y)) ∧
  ∀ b, w231743 c b → b ∉ w757149 → Le (z - ι a) (H.u b) x 1

lemma w645025 (a : K) (w757149 w560358 : Set K) (hb : w757149 ⊆ w560358) (y : F) (h : w767388 H a w757149 y) :
    w767388 H a w560358 y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  exact ⟨x, h1, h2, h3, fun b hb1 hb2 => h4 b hb1 (fun h' => hb2 (hb h'))⟩

lemma w739556 (a : K) (w757149 : Set K) (y y' : F) (h : w767388 H a w757149 y) (h' : w767388 H a w757149 y') :
    w767388 H a w757149 (y * y') := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  obtain ⟨x', w860464, h2', w977972, w110434⟩ := h'
  refine ⟨v274435 (z - ι a) x x', by rw [v939105, h1, w860464], fun ρ hρ => ?_, fun ha => ?_,
    fun b hb hb' => ?_⟩
  · rw [map_mul]; exact v908994 _ (w024070 H a ρ) _ _ _ _ (h2 ρ hρ) (h2' ρ hρ)
  · rw [map_mul]; exact v908994 _ (w761764 H a ha) _ _ _ _ (h3 ha) (w977972 ha)
  · rw [← one_mul (1 : Γ)]; exact v908994 _ (w761764 H b hb) _ _ _ _ (h4 b hb hb') (w110434 b hb hb')

lemma w910676 (a : K) (w757149 : Set K) (h : F) (hh : ∀ b, w231743 c b → b ∉ w757149 → H.u b h ≤ 1) :
    w767388 H a w757149 (h ^ 2) := by
  refine ⟨w663547 h, w344238 _ _, fun ρ _ => w481057 _ _ _, fun _ => w481057 _ _ _,
    fun b hb hb' => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [w663547]; rw [map_pow]; exact pow_le_one' (hh b hb hb') 2
  · simp [w663547]
  · simp [w663547]

lemma w855094 (a s : K) : w767388 H a ∅ (ι s) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq s two_pos
  have : ι s = (ι r) ^ 2 := by rw [← map_pow, hr]
  rw [this]; exact w910676 H a ∅ (ι r) (fun b hb _ => w438571 H b hb r)

lemma w733462 (a : K) (w757149 : Set K) : w767388 H a w757149 1 := by
  have := w910676 H a w757149 1 (fun b _ _ => by rw [map_one])
  rwa [one_pow] at this

lemma w071160 (a r : K) : w767388 H a ∅ (z - ι r) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a - r) two_pos
  refine ⟨⟨ι s, 1, 0⟩, ?_, ?_, ?_, ?_⟩
  · simp only [val]; rw [← map_pow, hs, map_sub]; ring
  · intro ρ hρ
    obtain ⟨h1, h2⟩ := w472255 H a ρ r hρ
    refine ⟨?_, ?_, ?_⟩
    · show H.v a ρ ((ι s) ^ 2) ≤ _
      rw [← map_pow, hs]; exact h1
    · show H.v a ρ ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one, w113621 H a ρ hρ]; exact h2
    · show H.v a ρ 0 ≤ _
      rw [map_zero]; exact zero_le
  · intro ha
    by_cases hra : r = a
    · subst hra
      refine ⟨?_, ?_, ?_⟩
      · show H.u r ((ι s) ^ 2) ≤ _
        rw [← map_pow, hs, sub_self, map_zero, map_zero]; exact zero_le
      · show H.u r ((z - ι r) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]
      · show H.u r 0 ≤ _
        rw [map_zero]; exact zero_le
    · rw [w184340 H a ha r hra]
      refine ⟨?_, ?_, ?_⟩
      · show H.u a ((ι s) ^ 2) ≤ _
        rw [← map_pow]; exact w438571 H a ha _
      · show H.u a ((z - ι a) * 1 ^ 2) ≤ _
        rw [one_pow, mul_one]; exact (w281673 H a ha).le
      · show H.u a 0 ≤ _
        rw [map_zero]; exact zero_le
  · intro b hb _
    refine ⟨?_, ?_, ?_⟩
    · show H.u b ((ι s) ^ 2) ≤ _
      rw [← map_pow]; exact w438571 H b hb _
    · show H.u b ((z - ι a) * 1 ^ 2) ≤ _
      rw [one_pow, mul_one]; exact (H.u b).map_sub_le (w730811 H b hb) (w438571 H b hb a)
    · show H.u b 0 ≤ _
      rw [map_zero]; exact zero_le

lemma w560699 (a r : K) (hz : z - ι r ≠ 0) : w767388 H a {r} (z - ι r)⁻¹ := by
  have := w739556 H a {r} _ _ (w645025 H a ∅ {r} (Set.empty_subset _) _ (w071160 H a r))
    (w910676 H a {r} (z - ι r)⁻¹ (fun b hb w751357 => by
      rw [map_inv₀, w184340 H b hb r (fun h => w751357 (by rw [h]; rfl)), inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this

lemma w572032 (a : K) (w757149 : Set K) (m : Multiset F) (hm : ∀ y ∈ m, w767388 H a w757149 y) :
    w767388 H a w757149 m.prod :=
  Multiset.prod_induction _ m (fun y y' h h' => w739556 H a w757149 y y' h h') (w733462 H a w757149) hm

lemma w699844 (P : Polynomial K) : Polynomial.aeval z P =
    ι P.leadingCoeff * (P.roots.map (fun r => z - ι r)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun r _ => ?_
  simp

lemma w393542 (a : K) (P : Polynomial K) : w767388 H a ∅ (Polynomial.aeval z P) := by
  rw [w699844]
  refine w739556 H a ∅ _ _ (w855094 H a _) (w572032 H a ∅ _ fun y hy => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hy
  exact w071160 H a r

lemma w927033 (a : K) (Q : Polynomial K) (hz : ∀ r, z - ι r ≠ 0) :
    w767388 H a {r | r ∈ Q.roots} (Polynomial.aeval z Q)⁻¹ := by
  rw [w699844, mul_inv, ← map_inv₀, ← Multiset.prod_map_inv]
  refine w739556 H a _ _ _ (w645025 H a ∅ _ (Set.empty_subset _) _ (w855094 H a _))
    (w572032 H a _ _ fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  exact w645025 H a {r} _ (by simpa using hr) _ (w560699 H a r (hz r))

section
variable {w : Valuation F Γ}

lemma w637390 {a b a' b' : F} (ha : w a ≤ 1) (hb' : w b' ≤ 1) (h1 : w (a - a') < 1)
    (h2 : w (b - b') < 1) : w (a * b - a' * b') < 1 := by
  have : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [this]
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left ha _) (by rw [one_mul]; exact h2)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_left hb' _) (by rw [one_mul]; exact h1)

lemma w442114 {a b : F} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, map_zero]; exact zero_lt_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w637390 (by rw [map_pow]; exact pow_le_one' ha n) hb ih h

lemma w520461 (X Y : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hY : ∀ i, w (Y i) ≤ 1)
    (h : ∀ i, w (X i - Y i) < 1) (e : Fin 3 → ℕ) :
    w (∏ i, X i ^ e i - ∏ i, Y i ^ e i) < 1 := by
  simp only [Fin.prod_univ_three]
  have p1 : ∀ i, w (X i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hX i) _
  have p2 : ∀ i, w (Y i ^ e i) ≤ 1 := fun i => by rw [map_pow]; exact pow_le_one' (hY i) _
  have d : ∀ i, w (X i ^ e i - Y i ^ e i) < 1 := fun i => w442114 (hX i) (hY i) (h i) _
  refine w637390 (by rw [map_mul]; exact mul_le_one' (p1 0) (p1 1)) (p2 2) ?_ (d 2)
  exact w637390 (p1 0) (p2 1) (d 0) (d 1)

lemma w799733 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (y : Fin 3 → K) (hX : ∀ i, w (X i) ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (h : ∀ i, w (X i - ι (y i)) < 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i - ι (∑ j ∈ s, cf j * ∏ i, y i ^ e j i)) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply w.map_sum_lt' zero_lt_one
  intro j _
  rw [map_mul, map_prod, ← mul_sub, map_mul]
  simp only [map_pow]
  refine lt_of_le_of_lt (mul_le_mul_left (hw _ (hc j)) _) ?_
  rw [one_mul]
  exact w520461 X (fun i => ι (y i)) hX (fun i => hw _ (hy i)) h (e j)

lemma w182879 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (X : Fin 3 → F) (hX : ∀ i, w (X i) ≤ 1) (hw : ∀ s : K, ‖s‖ ≤ 1 → w (ι s) ≤ 1) :
    w (∑ j ∈ s, ι (cf j) * ∏ i, X i ^ e j i) ≤ 1 := by
  apply w.map_sum_le
  intro j _
  rw [map_mul, map_prod]
  exact mul_le_one' (hw _ (hc j)) (Finset.prod_le_one fun i _ => by
    rw [map_pow]; exact pow_le_one' (hX i) _)
end

lemma w740673 {J : Type} (s : Finset J) (cf : J → K) (hc : ∀ j, ‖cf j‖ ≤ 1) (e : J → Fin 3 → ℕ)
    (y : Fin 3 → K) (hy : ∀ i, ‖y i‖ < 1) (hs : ∀ j ∈ s, ‖cf j‖ < 1 ∨ e j ≠ 0) :
    ‖∑ j ∈ s, cf j * ∏ i, y i ^ e j i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | w713276
  · simp
  obtain ⟨j, hj, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty w713276
    (fun j => cf j * ∏ i, y i ^ e j i)
  refine lt_of_le_of_lt hle ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow]
  have w399561 : ∀ t : Finset (Fin 3), ∏ i ∈ t, ‖y i‖ ^ e j i ≤ 1 := fun t =>
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (norm_nonneg _) _)
      (fun i _ => pow_le_one₀ (norm_nonneg _) (hy i).le)
  have hnn : ∀ t : Finset (Fin 3), 0 ≤ ∏ i ∈ t, ‖y i‖ ^ e j i := fun t =>
    Finset.prod_nonneg (fun i _ => pow_nonneg (norm_nonneg _) _)
  rcases hs j hj with h | h
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (w399561 _)
  · obtain ⟨i0, w802658⟩ := Function.ne_iff.mp h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    refine mul_lt_one_of_nonneg_of_lt_one_right (hc j)
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnn _)) ?_
    exact mul_lt_one_of_nonneg_of_lt_one_left (pow_nonneg (norm_nonneg _) _)
      (pow_lt_one₀ (norm_nonneg _) (hy i0) w802658) (w399561 _)

lemma v765269 (X : Fin 3 → F) (B : MvPolynomial (Fin 3) K) :
    MvPolynomial.aeval X B = ∑ d ∈ B.support, ι (B.coeff d) * ∏ i, X i ^ d i := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']

def w847231 (a : K) (w : Valuation F Γ) : Prop :=
  (∃ ρ, w668408 c a ρ ∧ w = H.v a ρ) ∨ (∃ b, w231743 c b ∧ w = H.u b)

lemma w830687 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) (s : K) (hs : ‖s‖ ≤ 1) :
    w (ι s) ≤ 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact w583718 H a ρ s hs
  · exact w438571 H b hb s

lemma w237397 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) (s : K) (hs : ‖s‖ = 1) :
    w (ι s) = 1 := by
  rcases hw with ⟨ρ, -, rfl⟩ | ⟨b, hb, rfl⟩
  · exact w781573 H a ρ s hs
  · exact w557438 H b hb s (by rintro rfl; simp at hs)

lemma w309476 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) : w 2 ≤ 1 := by
  have := w830687 H a hw 2 w221982
  rwa [map_ofNat] at this

lemma w673911 {a ρ : K} (hA : w668408 c a ρ) : ‖a‖ < 1 := by
  rcases hA.1 with h | rfl
  · exact h.1
  · simp

lemma w082181 (a ρ : K) (hA : w668408 c a ρ) : H.v a ρ z < 1 := by
  have := (H.v a ρ).map_add_lt (show H.v a ρ (z - ι a) < 1 by
      rw [w113621 H a ρ hA]; exact w255510 H a ρ ρ hA.2.2.1)
    (w255510 H a ρ a (w673911 hA))
  rwa [sub_add_cancel] at this

lemma w557916 (a ρ : K) (hA : w668408 c a ρ) : H.v a ρ (ι c / z) < 1 := by
  obtain ⟨l1, w079641⟩ := w472255 H a ρ 0 hA
  simp only [sub_zero, map_zero] at l1 w079641
  have hc : H.v a ρ (ι c) < H.v a ρ z := by
    rcases le_total ‖a‖ ‖ρ‖ with h | h
    · have h3 := hA.2.2.2
      rw [max_eq_right h] at h3
      exact lt_of_lt_of_le (w354568 H a ρ c ρ h3) w079641
    · have h3 := hA.2.2.2
      rw [max_eq_left h] at h3
      exact lt_of_lt_of_le (w354568 H a ρ c a h3) l1
  have hz : H.v a ρ z ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
  rw [map_div₀]
  apply lt_of_not_ge
  intro h1
  have := mul_le_mul_left h1 (H.v a ρ z)
  rw [one_mul, div_mul_cancel₀ _ hz] at this
  exact absurd hc (not_lt.mpr this)


lemma w879698 (t : F) (w : Valuation F Γ) (x : w062698 F) (m m' : Γ) (h : Le t w x m) (hm : m ≤ m') :
    Le t w x m' := ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.trans hm⟩

def w022064 (s : K) : K := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose

lemma w811431 (s : K) : w022064 s ^ 2 = s := (IsAlgClosed.exists_pow_nat_eq s two_pos).choose_spec

lemma w610036 (s : K) (hs : ‖s‖ ≤ 1) : ‖w022064 s‖ ≤ 1 := by
  have : ‖w022064 s‖ ^ 2 ≤ 1 := by rw [← norm_pow, w811431]; exact hs
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

def w519142 (a : K) (y : F) : Prop :=
  ∃ x : w062698 F, val (z - ι a) x = y ∧ ∀ w, w847231 H a w → Le (z - ι a) w x 1

lemma w381365 (a : K) {y y' : F} (h : w519142 H a y) (h' : w519142 H a y') : w519142 H a (y * y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', w860464, h2'⟩ := h'
  refine ⟨v274435 _ x x', by rw [v939105, h1, w860464], fun w hw => ?_⟩
  rw [← one_mul (1 : Γ)]; exact v908994 _ (w309476 H a hw) _ _ _ _ (h2 w hw) (h2' w hw)

lemma w859567 (a : K) {y y' : F} (h : w519142 H a y) (h' : w519142 H a y') : w519142 H a (y + y') := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨x', w860464, h2'⟩ := h'
  exact ⟨w490915 _ x x', by rw [v854966, h1, w860464], fun w hw =>
    v637389 _ (w309476 H a hw) _ _ _ (h2 w hw) (h2' w hw)⟩

lemma w800999 (a : K) (h : F) (hh : ∀ w, w847231 H a w → w h ≤ 1) : w519142 H a (h ^ 2) :=
  ⟨w663547 h, w344238 _ _, fun w hw => w879698 _ _ _ _ _ (w481057 _ _ _)
    (by rw [map_pow]; exact pow_le_one' (hh w hw) 2)⟩

lemma w860030 (a : K) : w519142 H a 0 := by
  have := w800999 H a 0 (fun w _ => by rw [map_zero]; exact zero_le)
  rwa [sq, mul_zero] at this

lemma w590520 (a : K) : w519142 H a 1 := by
  have := w800999 H a 1 (fun w _ => by rw [map_one])
  rwa [one_pow] at this

lemma w025594 (a s : K) (hs : ‖s‖ ≤ 1) : w519142 H a (ι s) := by
  have := w800999 H a (ι (w022064 s)) (fun w hw => w830687 H a hw _ (w610036 s hs))
  rwa [← map_pow, w811431] at this

lemma w730369 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, w519142 H a (f j)) :
    w519142 H a (∑ j ∈ s, f j) :=
  Finset.sum_induction f (w519142 H a) (fun _ _ => w859567 H a) (w860030 H a) h

lemma w727849 (a : K) {J : Type} (s : Finset J) (f : J → F) (h : ∀ j ∈ s, w519142 H a (f j)) :
    w519142 H a (∏ j ∈ s, f j) :=
  Finset.prod_induction f (w519142 H a) (fun _ _ => w381365 H a) (w590520 H a) h

lemma w587111 (a : K) {y : F} (h : w519142 H a y) (n : ℕ) : w519142 H a (y ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact w590520 H a
  | succ n ih => rw [pow_succ]; exact w381365 H a ih h

lemma w945600 (a : K) {y : F} (h : w519142 H a y) (h1 : ∀ w, w847231 H a w → w y = 1) : w519142 H a y⁻¹ := by
  by_cases hy : y = 0
  · rw [hy, inv_zero]; exact w860030 H a
  have := w381365 H a h (w800999 H a y⁻¹ (fun w hw => by rw [map_inv₀, h1 w hw, inv_one]))
  rwa [sq, ← mul_assoc, mul_inv_cancel₀ hy, one_mul] at this

def v617636 (a : K) : w062698 F := ⟨ι (w022064 a), 1, 0⟩

lemma w027456 (a : K) : val (z - ι a) (v617636 a) = z := by
  simp only [val, v617636]; rw [← map_pow, w811431]; ring

lemma w641025 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) : w (z - ι a) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · rw [w113621 H a ρ hρ]; exact w583718 H a ρ ρ hρ.2.2.1.le
  · exact (H.u b).map_sub_le (w730811 H b hb) (w438571 H b hb a)

lemma w699924 (a : K) (ha : ‖a‖ ≤ 1) : w519142 H a z :=
  ⟨v617636 a, w027456 a, fun w hw =>
    ⟨by rw [map_pow]; exact pow_le_one' (w830687 H a hw _ (w610036 a ha)) 2,
    by simp only [v617636]; rw [one_pow, mul_one]; exact w641025 H a hw, by simp [v617636]⟩⟩

lemma w199636 (a : K) (hc : c ≠ 0) {w : Valuation F Γ} (hw : w847231 H a w) :
    Le (z - ι a) w (v617636 a) (w z) := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · obtain ⟨l1, w079641⟩ := w472255 H a ρ 0 hρ
    simp only [sub_zero, map_zero] at l1 w079641
    refine ⟨by simp only [v617636]; rw [← map_pow, w811431]; exact l1, ?_, by simp [v617636]⟩
    simp only [v617636]; rw [one_pow, mul_one, w113621 H a ρ hρ]; exact w079641
  · have w055743 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have w922698 : H.u b z = 1 := by simpa using w184340 H b hb 0 w055743.symm
    rw [w922698]
    refine ⟨by simp only [v617636]; rw [map_pow]; exact pow_le_one' (w438571 H b hb _) 2, ?_, by simp [v617636]⟩
    simp only [v617636]; rw [one_pow, mul_one]; exact (H.u b).map_sub_le (w730811 H b hb) (w438571 H b hb a)

lemma w839579 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) : w (ι c / z) ≤ 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · exact (w557916 H a ρ hρ).le
  · by_cases hc : c = 0
    · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
      rw [e0, map_zero]; exact zero_le
    have w055743 : b ≠ 0 := by
      rintro rfl; rcases hb.2 with h | h
      · exact hc h
      · simp at h; exact absurd h (not_lt.mpr (norm_nonneg c))
    have w922698 : H.u b z = 1 := by simpa using w184340 H b hb 0 w055743.symm
    rw [map_div₀, w922698, div_one]; exact w438571 H b hb c

lemma w125931 (a : K) (hz : z ≠ 0) : w519142 H a (ι c / z) := by
  by_cases hc : c = 0
  · have e0 : ι c / z = 0 := by rw [hc, map_zero, zero_div]
    rw [e0]; exact w860030 H a
  have e : ι c / z = z * (ι (w022064 c) / z) ^ 2 := by
    rw [div_pow, ← map_pow, w811431]; field_simp
  refine ⟨v274435 _ (v617636 a) (w663547 (ι (w022064 c) / z)), by rw [v939105, w027456, w344238, ← e], fun w hw => ?_⟩
  refine w879698 _ _ _ _ _ (v908994 _ (w309476 H a hw) _ _ _ _ (w199636 H a hc hw) (w481057 _ _ _)) ?_
  rw [← map_mul, ← e]; exact w839579 H a hw

def e2 (m : Fin 3 →₀ ℕ) : Fin 3 → ℕ := ![m 0, m 1, 2 * (m 2 / 2)]

def w781799 (Ψ : MvPolynomial (Fin 3) K) (X : Fin 3 → F) : F :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), ι (Ψ.coeff m) * ∏ i, X i ^ e2 m i

def w632145 (Ψ : MvPolynomial (Fin 3) K) (y : Fin 3 → K) : K :=
  ∑ m ∈ Ψ.support.filter (fun m => m 2 % 2 = 1), Ψ.coeff m * ∏ i, y i ^ e2 m i


variable {η : F} (hf : H.w077896 η)
include hf

lemma w514629 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) : ∃ y : Fin 3 → K, (∀ i, ‖y i‖ < 1) ∧
    ∀ i, w (![z, ι c / z, η] i - ι (y i)) < 1 := by
  rcases hw with ⟨ρ, hρ, rfl⟩ | ⟨b, hb, rfl⟩
  · refine ⟨fun _ => 0, fun _ => by simp, fun i => ?_⟩
    fin_cases i
    · simpa using w082181 H a ρ hρ
    · simpa using w557916 H a ρ hρ
    · simpa using hf.small a ρ hρ
  · obtain ⟨s, hs, w428549⟩ := hf.value b hb
    by_cases hc : c = 0
    · refine ⟨![b, 0, s], fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · simpa using hb.1
        · simp
        · simpa using hs
      · fin_cases i
        · simpa using w281673 H b hb
        · simp [hc]
        · simpa using w428549
    have hcb : ‖c‖ < ‖b‖ := hb.2.resolve_left hc
    have w055743 : b ≠ 0 := by rintro rfl; simp at hcb; exact absurd hcb (not_lt.mpr (norm_nonneg c))
    have w922698 : H.u b z = 1 := by simpa using w184340 H b hb 0 w055743.symm
    have w333658 : z ≠ 0 := by
      intro h
      have h2 : H.u b z = 0 := (Valuation.zero_iff _).mpr h
      rw [w922698] at h2; exact one_ne_zero h2
    refine ⟨![b, c / b, s], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simpa using hb.1
      · show ‖c / b‖ < 1
        rw [norm_div, div_lt_one (norm_pos_iff.mpr w055743)]; exact hcb
      · simpa using hs
    · fin_cases i
      · simpa using w281673 H b hb
      · show H.u b (ι c / z - ι (c / b)) < 1
        have e : ι c / z - ι (c / b) = -(ι (c / b)) * (z - ι b) / z := by
          have : (ι b) ≠ 0 := (map_ne_zero _).mpr w055743
          rw [map_div₀]; field_simp; ring
        rw [e, map_div₀, map_mul, Valuation.map_neg, w922698, div_one,
          w557438 H b hb _ (div_ne_zero hc w055743), one_mul]
        exact w281673 H b hb
      · simpa using w428549

lemma w418862 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) (i : Fin 3) :
    w (![z, ι c / z, η] i) ≤ 1 := by
  obtain ⟨y, hy, h⟩ := w514629 H hf a hw
  have := w.map_add_le (h i).le (w830687 H a hw (y i) (hy i).le)
  rwa [sub_add_cancel] at this


lemma w665252 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) : w (MvPolynomial.aeval ![z, ι c / z, η] B) ≤ 1 := by
  rw [v765269]
  exact w182879 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ (w418862 H hf a hw)
    (w830687 H a hw)

lemma w175434 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) (B : MvPolynomial (Fin 3) K)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (h0 : ‖B.coeff 0‖ = 1) :
    w (MvPolynomial.aeval ![z, ι c / z, η] B) = 1 := by
  obtain ⟨y, hy, hres⟩ := w514629 H hf a hw
  have hd := w799733 B.support (fun d => B.coeff d) hB (fun d => ⇑d) _ y (w418862 H hf a hw)
    (fun i => (hy i).le) hres (w830687 H a hw)
  set S := ∑ d ∈ B.support, B.coeff d * ∏ i, y i ^ d i with hS
  have w360128 : (0 : Fin 3 →₀ ℕ) ∈ B.support := MvPolynomial.mem_support_iff.mpr (by
    intro h; rw [h, norm_zero] at h0; exact zero_ne_one h0)
  have hn : ‖S‖ = 1 := by
    rw [hS, Finset.sum_eq_add_sum_sdiff_singleton_of_mem w360128]
    have hr := w740673 (B.support \ {0}) (fun d => B.coeff d) hB (fun d => ⇑d) y hy (fun d hd => by
      right; rw [Ne, Finsupp.coe_eq_zero]
      exact (Finset.mem_sdiff.mp hd).2 ∘ Finset.mem_singleton.mpr)
    simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h0]; exact hr.ne'), h0]
    exact max_eq_left hr.le
  rw [← v765269] at hd
  have := (w).map_add_eq_of_lt_right (x := MvPolynomial.aeval ![z, ι c / z, η] B - ι S)
    (y := ι S) (by rw [w237397 H a hw S hn]; exact hd)
  rwa [sub_add_cancel, w237397 H a hw S hn] at this

omit hf in
lemma w893867 (e : Fin 3 → ℕ) :
    ∏ i, ![z, ι c / z, η] i ^ e i = z ^ e 0 * (ι c / z) ^ e 1 * η ^ e 2 := by
  simp [Fin.prod_univ_three]

omit hf in
lemma w128049 (Φ : MvPolynomial (Fin 3) K) : MvPolynomial.aeval ![z, ι c / z, η] Φ =
    (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
    η * ∑ m ∈ Φ.support.filter (fun m => m 2 % 2 = 1),
      ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i := by
  rw [v765269, ← Finset.sum_filter_add_sum_filter_not Φ.support (fun m => m 2 % 2 = 1),
    add_comm, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k := ⟨m 2 / 2, by omega⟩
    rw [w893867, w893867]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, Nat.mul_div_cancel_left k two_pos]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have h2 := (Finset.mem_filter.mp hm).2
    obtain ⟨k, hk⟩ : ∃ k, m 2 = 2 * k + 1 := ⟨m 2 / 2, by omega⟩
    have w053627 : (2 * k + 1) / 2 = k := by omega
    rw [w893867, w893867]
    simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hk, w053627]
    ring

omit hf in
lemma w234287 (a : K) (ha : w231743 c a ∨ a = 0) (hc1 : ‖c‖ < 1) : ∃ ρ, w668408 c a ρ := by
  by_cases hc : c = 0
  · obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one K
    exact ⟨x, ha, norm_pos_iff.mp hx0, hx1, by rw [hc, norm_zero]; exact lt_max_of_lt_right hx0⟩
  have hr0 : w022064 c ≠ 0 := by intro h; apply hc; rw [← w811431 c, h]; ring
  have hn : ‖w022064 c‖ ^ 2 = ‖c‖ := by rw [← norm_pow, w811431]
  have hpos : 0 < ‖w022064 c‖ := norm_pos_iff.mpr hr0
  have hlt : ‖w022064 c‖ < 1 := by
    by_contra h; nlinarith [not_lt.mp h]
  refine ⟨w022064 c, ha, hr0, hlt, lt_max_of_lt_right ?_⟩
  rw [← hn]; nlinarith

variable {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (he : v961944 z c η Φ)
include he

lemma w237767 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (m : Fin 3 →₀ ℕ) :
    w519142 H a (ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) := by
  rw [w893867]
  simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  rw [pow_mul']
  refine w381365 H a (w025594 H a _ (he.int m)) (w381365 H a (w381365 H a
    (w587111 H a (w699924 H a ha) _) (w587111 H a (w125931 H a hz) _)) (w800999 H a _ fun w hw => ?_))
  rw [map_pow]; exact pow_le_one' (by simpa using w418862 H hf a hw 2) _

lemma w410605 (a : K) {w : Valuation F Γ} (hw : w847231 H a w) :
    w ((1 : F) - w781799 (p := p) (F := F) Φ (![z, ι c / z, η] : Fin 3 → F)) = 1 := by
  obtain ⟨y, hy, hres⟩ := w514629 H hf a hw
  have w579870 := w799733 (p := p) (Φ.support.filter (fun m => m 2 % 2 = 1)) (fun m => Φ.coeff m)
    he.int e2 _ y (w418862 H hf a hw) (fun i => (hy i).le) hres (w830687 H a hw)
  have hd : w (w781799 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (w632145 (p := p) Φ y)) < 1 := w579870
  have hS1 : ‖w632145 (p := p) Φ y‖ < 1 := w740673 _ (fun m => Φ.coeff m) he.int e2 y hy (fun m hm => by
    by_cases he0 : e2 m = 0
    · left
      have h2 := (Finset.mem_filter.mp hm).2
      have c0 := congrFun he0 0
      have c1 := congrFun he0 1
      have c2 := congrFun he0 2
      simp only [e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply] at c0 c1 c2
      have hm1 : m = Finsupp.single 2 1 := by
        ext i; fin_cases i <;> simp <;> omega
      rw [hm1]; exact he.one
    · exact Or.inr he0)
  have w828293 : ‖1 - w632145 (p := p) Φ y‖ = 1 := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_one, norm_neg]; exact hS1.ne'), norm_one, norm_neg]
    exact max_eq_left hS1.le
  have e : (1 : F) - w781799 (p := p) (F := F) Φ ![z, ι c / z, η] =
      ι (1 - w632145 (p := p) Φ y) +
        -(w781799 (p := p) (F := F) Φ ![z, ι c / z, η] - ι (w632145 (p := p) Φ y)) := by
    rw [map_sub, map_one]; ring
  rw [e, w.map_add_eq_of_lt_left, w237397 H a hw _ w828293]
  rw [Valuation.map_neg, w237397 H a hw _ w828293]; exact hd

lemma w552093 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w) : w519142 H a η := by
  have hsplit : MvPolynomial.aeval ![z, ι c / z, η] Φ =
      (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) +
      η * w781799 (p := p) (F := F) Φ ![z, ι c / z, η] := w128049 Φ
  have h1 : ∀ w, w847231 H a w → w (1 - w781799 (p := p) (F := F) Φ ![z, ι c / z, η]) = 1 :=
    fun w hw => w410605 H hf he a hw
  have w713276 : (1 : F) - w781799 (p := p) (F := F) Φ ![z, ι c / z, η] ≠ 0 := by
    obtain ⟨w, hw⟩ := hex
    intro h0; have := h1 w hw; rw [h0, map_zero] at this; exact zero_ne_one this
  have hodd : w519142 H a (w781799 (p := p) (F := F) Φ ![z, ι c / z, η]) :=
    w730369 H a _ _ fun m _ => w237767 H hf he a ha hz m
  have heq : η = (∑ m ∈ Φ.support.filter (fun m => ¬ m 2 % 2 = 1),
        ι (Φ.coeff m) * ∏ i, ![z, ι c / z, η] i ^ e2 m i) *
      (1 - w781799 (p := p) (F := F) Φ ![z, ι c / z, η])⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ w713276]
    linear_combination he.root.trans hsplit
  rw [heq]
  refine w381365 H a (w730369 H a _ _ fun m _ => w237767 H hf he a ha hz m) (w945600 H a ?_ h1)
  have e : (1 : F) - w781799 (p := p) (F := F) Φ ![z, ι c / z, η] =
      1 + ι (-1) * w781799 (p := p) (F := F) Φ ![z, ι c / z, η] := by
    rw [map_neg, map_one]; ring
  rw [e]
  exact w859567 H a (w590520 H a) (w381365 H a (w025594 H a _ (by simp)) hodd)

lemma w988795 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w) (i : Fin 3) :
    w519142 H a (![z, ι c / z, η] i) := by
  fin_cases i
  · exact w699924 H a ha
  · exact w125931 H a hz
  · exact w552093 H hf he a ha hz hex

lemma w113208 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w)
    (A : MvPolynomial (Fin 3) K) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) :
    w519142 H a (MvPolynomial.aeval ![z, ι c / z, η] A) := by
  rw [v765269]
  exact w730369 H a _ _ fun d _ => w381365 H a (w025594 H a _ (hA d))
    (w727849 H a _ _ fun i _ => w587111 H a (w988795 H hf he a ha hz hex i) _)

lemma w607864 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w) (g : F)
    (hg : g ∈ v807956 z c η) : w519142 H a g ∧ ∀ w, w847231 H a w → w g ≤ 1 := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := hg
  constructor
  · rw [div_eq_mul_inv]
    exact w381365 H a (w113208 H hf he a ha hz hex A hA) (w945600 H a
      (w113208 H hf he a ha hz hex B hB) (fun w hw => w175434 H hf a hw B hB hB0))
  · intro w hw
    rw [map_div₀, w175434 H hf a hw B hB hB0, div_one]
    exact w665252 H hf a hw A hA

lemma w726736 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w) (g : F)
    (hg : g ∈ v807956 z c η) (hg' : g⁻¹ ∈ v807956 z c η) (hg0 : g ≠ 0) : ∀ w, w847231 H a w → w g = 1 := by
  intro w hw
  have a1 := (w607864 H hf he a ha hz hex g hg).2 w hw
  have a2 := (w607864 H hf he a ha hz hex g⁻¹ hg').2 w hw
  rw [map_inv₀] at a2
  have hw0 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  apply le_antisymm a1
  by_contra hlt
  have := mul_lt_one_of_lt_of_le (not_le.mp hlt) a2
  rw [mul_inv_cancel₀ hw0] at this
  exact lt_irrefl _ this

lemma w287173 (a : K) (ha : ‖a‖ ≤ 1) (hz : z ≠ 0) (hex : ∃ w, w847231 H a w) (g : F)
    (hg : g ∈ v807956 z c η) (hg' : g⁻¹ ∈ v807956 z c η) (hg0 : g ≠ 0) : w767388 H a ∅ g := by
  obtain ⟨x, hx1, hx2⟩ := (w607864 H hf he a ha hz hex g hg).1
  have h1 := w726736 H hf he a ha hz hex g hg hg' hg0
  refine ⟨x, hx1, fun ρ hρ => ?_, fun w660186 => ?_, fun b hb _ => hx2 _ (Or.inr ⟨b, hb, rfl⟩)⟩
  · have hw : w847231 H a (H.v a ρ) := Or.inl ⟨ρ, hρ, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw
  · have hw : w847231 H a (H.u a) := Or.inr ⟨a, w660186, rfl⟩
    rw [h1 _ hw]; exact hx2 _ hw

omit hf he in
lemma w919412 (b : K) (hb : w231743 c b) (P : Polynomial K) (hP : P ≠ 0) (w523364 : b ∉ P.roots) :
    H.u b (Polynomial.aeval z P) = 1 := by
  rw [w699844, map_mul, w557438 H b hb _ (Polynomial.leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact w184340 H b hb r (fun h => w523364 (h ▸ hr))

omit hf he in
lemma w745456 (b : K) (hb : w231743 c b) (Q : Polynomial K) (w959584 : b ∈ Q.roots) :
    H.u b (Polynomial.aeval z Q) < 1 := by
  rw [w699844]
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem w959584
  rw [hs, Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul]
  have h2 : H.u b (s.map fun r => z - ι r).prod ≤ 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_induction (· ≤ 1) _ (fun x y hx hy => mul_le_one' hx hy) le_rfl ?_
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    show H.u b (z - ι r) ≤ 1
    exact (H.u b).map_sub_le (w730811 H b hb) (w438571 H b hb r)
  exact lt_of_le_of_lt (mul_le_mul' (w438571 H b hb _) (mul_le_mul' le_rfl h2))
    (by rw [one_mul, mul_one]; exact w281673 H b hb)

end

lemma w765667 : w514921 := by
  intro p _ F _ _ D _ z c η Φ H he hf w156763 a ha
  have hz : ∀ r : PadicAlgCl p, z - algebraMap (PadicAlgCl p) F r ≠ 0 := by
    intro r h; apply he.free; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap r
  have w333658 : z ≠ 0 := by simpa using hz 0
  have hex : ∃ w, w847231 H a w := by
    obtain ⟨ρ, hρ⟩ := w234287 a ha H.thin
    exact ⟨_, Or.inl ⟨ρ, hρ, rfl⟩⟩
  have w350689 : ‖a‖ ≤ 1 := by
    rcases ha with h | rfl
    · exact h.1.le
    · simp
  have hpz : ∀ P : Polynomial (PadicAlgCl p), P ≠ 0 → Polynomial.aeval z P ≠ 0 :=
    fun P hP h => he.free ⟨P, hP, h⟩
  have key : ∀ g : F, ∃ x : w062698 F, val (z - algebraMap _ F a) x = g ∧
      (∀ ρ, w668408 c a ρ → Le (z - algebraMap _ F a) (H.v a ρ) x (H.v a ρ g)) ∧
      (w231743 c a → Le (z - algebraMap _ F a) (H.u a) x (H.u a g)) ∧
      ∀ b, w231743 c b → H.u b g ≤ 1 → Le (z - algebraMap _ F a) (H.u b) x 1 := by
    intro g
    by_cases hg : g = 0
    · have e : ∀ w : Valuation F Γ, Le (z - algebraMap _ F a) w (w663547 0) (w g) := fun w => by
        have := w481057 (z - algebraMap _ F a) w 0
        rw [sq, mul_zero] at this; rw [hg]; exact this
      refine ⟨w663547 0, by rw [w344238, hg]; ring, fun ρ _ => e _, fun _ => e _, fun b _ hgb => ?_⟩
      exact w879698 _ _ _ _ _ (e _) hgb
    obtain ⟨P, Q, hcop, hP, hQ, hw0, w492100⟩ := w156763 g hg
    have hP' := hpz P hP
    have hQ' := hpz Q hQ
    set w579066 := g * Polynomial.aeval z Q / Polynomial.aeval z P with w747560
    have w620946 : w579066 ≠ 0 := div_ne_zero (mul_ne_zero hg hQ') hP'
    have w573671 : w579066⁻¹ ∈ v807956 z c η := by rw [w747560, inv_div]; exact w492100
    have w731111 : g = Polynomial.aeval z P * (Polynomial.aeval z Q)⁻¹ * w579066 := by
      rw [w747560]; field_simp
    have w926297 := w739556 H a _ _ _ (w739556 H a _ _ _
      (w645025 H a ∅ _ (Set.empty_subset _) _ (w393542 H a P)) (w927033 H a Q hz))
      (w645025 H a ∅ _ (Set.empty_subset _) _ (w287173 H hf he a w350689 w333658 hex w579066 hw0 w573671 w620946))
    rw [← w731111] at w926297
    obtain ⟨x, hx1, hx2, hx3, w501123⟩ := w926297
    refine ⟨x, hx1, hx2, hx3, fun b hb hgb => w501123 b hb fun w959584 => ?_⟩
    have w161357 : b ∈ Q.roots := w959584
    have w523364 : b ∉ P.roots := by
      intro w523364
      obtain ⟨u, v, huv⟩ := hcop
      have := congrArg (Polynomial.eval b) huv
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        (Polynomial.mem_roots hP).mp w523364, (Polynomial.mem_roots hQ).mp w161357, Polynomial.eval_one]
        at this
      simp at this
    have h1 := w919412 H b hb P hP w523364
    have h2 := w745456 H b hb Q w161357
    have h3 := w726736 H hf he a w350689 w333658 hex w579066 hw0 w573671 w620946 (H.u b) (Or.inr ⟨b, hb, rfl⟩)
    have e : g * Polynomial.aeval z Q = Polynomial.aeval z P * w579066 := by
      rw [w747560]; field_simp
    have := congrArg (H.u b) e
    rw [map_mul, map_mul, h1, h3, one_mul] at this
    have h4 := mul_le_mul' hgb (le_refl (H.u b (Polynomial.aeval z Q)))
    rw [this, one_mul] at h4
    exact absurd (lt_of_le_of_lt h4 h2) (lt_irrefl _)
  choose X hX using key
  refine ⟨fun g => (X g).A, fun g => (X g).B, fun g => (X g).C, fun g => (hX g).1.symm,
    fun ρ hρ g => (hX g).2.1 ρ hρ, fun w660186 g => (hX g).2.2.1 w660186, fun b g hb hgb => ?_⟩
  obtain ⟨l1, w079641, w166225⟩ := (hX g).2.2.2 b hb hgb
  refine ⟨(pow_le_one_iff two_ne_zero).mp (by rwa [map_pow] at l1), ?_, w166225⟩
  by_cases hab : a = b
  · subst hab; exact w846905 H a hb _ w079641
  · rw [map_mul, w184340 H b hb a hab, one_mul, map_pow] at w079641
    exact (pow_le_one_iff two_ne_zero).mp w079641


end w223344

theorem w223344 : w514921 := by
  exact w223344.w765667

end w439130.w559789
