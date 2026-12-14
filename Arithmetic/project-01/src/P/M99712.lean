import P.M03766

set_option autoImplicit false
noncomputable section
namespace w299695.P
open w810138 Matrix Complex
open w810138.w468798 (w541248 w612121 sym w074208 w624951)
variable {g : ℕ}

theorem w435135.v585129 {M : ℕ} (h : w435135 g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem w435135.v224196 {M : ℕ} (h : w435135 g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem v715385 (w664351 : w878967) (w075181 : w230998) (w767747 : w456951) {M : ℕ} (hM : w435135 g M) (c : w529675 g M) :
    ∃ z : (w529675 g M × w529675 g M × w529675 g M) × (Fin 4 → w529675 g M) → ℂ, ∀ v ∈ w624951 g, ∀ s t : w217210 g,
      w268332 M c (w337609 s) v * w385834 M 0 0 (w337609 t) v * w385834 M 0 (fun i => c i) 1 v * w744651 M v =
      ∑ d, z d * (w268332 M (d.2 0) (w337609 ((1 / 2 : ℂ) • (s + t))) v * w268332 M (d.2 1) (w337609 ((1 / 2 : ℂ) • (s + t))) v *
        (w268332 M (d.2 2) (w337609 ((1 / 2 : ℂ) • (s - t))) v * w268332 M (d.2 3) (w337609 ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := w075181 g M 0 0 hM.v585129 hM.v224196
  obtain ⟨w617143, p1, h1⟩ := w075181 g M 0 (fun i => c i) hM.v585129 hM.v224196
  have : ∀ a : w529675 g M × w529675 g M × w529675 g M, ∃ Z : (Fin 4 → w529675 g M) → ℂ, ∀ v ∈ w624951 g, ∀ s t : w217210 g,
      w268332 M c (w337609 s) v * (z0 a.1 * w268332 M a.1 (w337609 t) v) * (w617143 a.2.1 * w268332 M a.2.1 1 v) * (z0 a.2.2 * w268332 M a.2.2 1 v) =
      ∑ d, Z d * (w268332 M (d 0) (w337609 ((1 / 2 : ℂ) • (s + t))) v * w268332 M (d 1) (w337609 ((1 / 2 : ℂ) • (s + t))) v *
        (w268332 M (d 2) (w337609 ((1 / 2 : ℂ) • (s - t))) v * w268332 M (d 3) (w337609 ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * w617143 b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination w268332 M c (w337609 s) v * w268332 M a (w337609 t) v * w268332 M b 1 v * w268332 M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, w512847⟩ := w767747 g M ![c, a, b, e] hM.v585129 hM.v224196 fun i => by
        have w456038 := p0 a h.1.1 i
        have w475049 := p1 b h.1.2 i
        have w303567 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at w456038 w303567 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * w617143 b * z0 e * Z d, fun v w573381 s t => ?_⟩
      have k : w268332 M c (w337609 s) v * w268332 M a (w337609 t) v * w268332 M b 1 v * w268332 M e 1 v = _ := w512847 v w573381 s t
      simp only [mul_assoc (z0 a * w617143 b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z w512847 using this
  refine ⟨fun d => Z d.1 d.2, fun v w573381 s t => ?_⟩
  rw [Fintype.sum_prod_type, w744651, h0 _ (w587922 w664351 t) v w573381, h1 _ (w660314 w664351) v w573381, h0 _ (w660314 w664351) v w573381]
  simp only [← w512847 _ v w573381 s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def w885804 (w : w217210 g) (v : w541248 g) (u : w217210 g) : ℂ := u ⬝ᵥ (w469781 M v)⁻¹ *ᵥ w
def v306299 (w : w217210 g) (v : w541248 g) : ℂ := w ⬝ᵥ v674267 M v *ᵥ w
def w626790 (μ : (w217210 g → ℂ) → w541248 g → ℂ) (w : w217210 g) (v : w541248 g) : ℕ → ℂ → ℂ := v413562 (v306299 M w v) (w744651 M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (w469781 M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (w469781 M v)⁻¹ *ᵥ w)) v
def w891873 (w : w217210 g) (v : w541248 g) : ℕ → w217210 g → ℂ
  | 0 => 1
  | 1 => w885804 M w v
  | 2 => fun u => w885804 M w v u ^ 2 - v306299 M w v * 1
  | 3 => fun u => w885804 M w v u ^ 3 - 3 * v306299 M w v * w885804 M w v u
  | _ + 4 => fun u => w885804 M w v u ^ 4 - 6 * v306299 M w v * w885804 M w v u ^ 2 + 3 * v306299 M w v ^ 2 * 1
variable {M}
theorem w619067 (w664351 : w878967) (w : w217210 g) (v : w541248 g) : ∀ k, w043594 (w891873 M w v k)
  | 0 => w660314 w664351
  | 1 => w195034 w664351 _
  | 2 => w878220 w664351 (w047932 w664351 (w195034 w664351 _) 2) (w777558 w664351 _)
  | 3 => w878220 w664351 (w047932 w664351 (w195034 w664351 _) 3) (w689460 w664351 (w777558 w664351 _) (w195034 w664351 _))
  | _ + 4 => w476676 w664351 (w878220 w664351 (w047932 w664351 (w195034 w664351 _) 4) (w689460 w664351 (w777558 w664351 _) (w047932 w664351 (w195034 w664351 _) 2)))
      (w777558 w664351 _)

theorem w012091 (w664351 : w878967) {μ : (w217210 g → ℂ) → w541248 g → ℂ} (hμ : w075604 μ) (w : w217210 g) {v : w541248 g} (w573381 : v ∈ w624951 g) (k : ℕ)
    (hk : k < 5) : w626790 M μ w v k 0 = μ (w891873 M w v k) v / w744651 M v := by
  have y : w043594 (w885804 M w v) := w195034 w664351 _
  have c := fun z => w777558 (g := g) w664351 z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [w626790, v413562, w891873, o]
  · simp only [w626790, v413562, w891873]; simp; rfl
  · simp only [w891873]
    rw [hμ.sub' w664351 w573381 (w047932 w664351 y 2) (c _), hμ.w040872]
    simp only [w626790, v413562, w885804]; simp [sub_eq_add_neg]
  · simp only [w891873]
    rw [hμ.sub' w664351 w573381 (w047932 w664351 y 3) (w689460 w664351 (c _) y), hμ.w040872]
    simp only [w626790, v413562]; simp [sub_eq_add_neg]; rfl
  · simp only [w891873]
    rw [hμ.add' w573381 (w878220 w664351 (w047932 w664351 y 4) (w689460 w664351 (c _) (w047932 w664351 y 2))) (c _),
      hμ.sub' w664351 w573381 (w047932 w664351 y 4) (w689460 w664351 (c _) (w047932 w664351 y 2)), hμ.w040872, hμ.w040872]
    simp only [w626790, v413562, w885804]; simp [sub_eq_add_neg]

theorem w443299 (w : w217210 g) (v : w541248 g) (u : w217210 g) : w885804 M w v u = ∑ i, w i * w951289 M v i u := by
  rw [w885804, dotProduct_mulVec, dotProduct_comm]; rfl

theorem w273378 (w410163 : w914625) (hM : w435135 g M) {v : w541248 g} (w573381 : v ∈ w583508 g) (c : w613553 g → ℕ) : w385834 M 0 c 1 v ≠ 0 := by
  simpa [w221971] using ((w410163 g M hM).2.2 v w573381).1 none none c

theorem w247277 (w664351 : w878967) (w410163 : w914625) (hM : w435135 g M) (w : w217210 g) {v : w541248 g} (w573381 : v ∈ w583508 g) :
    w385834 M 0 0 (w891873 M w v 2) v = 0 := by
  have hH := w555021 w664351 w573381
  have f := w560035 w664351 hM 0 0
  have h0 : w744651 M v ≠ 0 := w273378 w410163 hM w573381 0
  set W := (w469781 M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => w885804 M w v u ^ 2) = fun u : w217210 g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [w885804, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : v306299 M w v = W ⬝ᵥ v817012 M v *ᵥ W := by
    rw [v306299, v674267, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [w891873]
  rw [f.sub' w664351 hH (w047932 w664351 (show w043594 (w885804 M w v) from w195034 w664351 _) 2) (w777558 w664351 _), f.w040872, e1,
    f.v078602 w664351 hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => w689460 w664351 (w057905 w664351 p.1) (w057905 w664351 p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * w744651 M v
  simp only [dotProduct, mulVec, v817012, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem w483437 (w664351 : w878967) (w075181 : w230998) (w767747 : w456951) (w410163 : w914625) (hM : w435135 g M) (w : w217210 g) (c : w529675 g M) (k : ℕ) (hk : k < 5) :
    v921748 (w353116 M) 90 fun v => w268332 M c (w891873 M w v k) v / w744651 M v := by
  let a : w529675 g M → ℕ → w541248 g → ℂ := fun c k v => w626790 M (w268332 M c) w v k 0
  have w986238 : ∀ c k, k < 5 → ∀ v ∈ w583508 g, a c k v = w268332 M c (w891873 M w v k) v / w744651 M v := fun c k hk v w573381 =>
    w012091 w664351 (w289422 w664351 M c) w (w555021 w664351 w573381) k hk
  have a0 : ∀ c, v921748 (w353116 M) 1 (a c 0) := fun c => (v921748.v910903 (φ := w353116 M) (Sum.inl c)).congr fun v w573381 => w986238 c 0 (by norm_num) v w573381
  have a1 : ∀ c, v921748 (w353116 M) 1 (a c 1) := fun c =>
    (v921748.v078602 Finset.univ fun i => (v921748.v910903 (φ := w353116 M) (.inr (.inl (c, i)))).w040872 (w i)).congr fun v w573381 => by
      rw [w986238 c 1 (by norm_num) v w573381, w891873, funext (w443299 w v), (w289422 w664351 M c).v078602 w664351 (w555021 w664351 w573381) _ _ (w067082 w664351 M v),
        Finset.sum_div]
      simp only [w353116, mul_div_assoc]
  have K : ∀ c, ∃ z : (w529675 g M × w529675 g M × w529675 g M) × (Fin 4 → w529675 g M) → ℂ, ∀ v ∈ w583508 g,
      let G := fun (d : _ × (Fin 4 → w529675 g M)) k => v780494 (w626790 M (w268332 M (d.2 0)) w v) (w626790 M (w268332 M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → w529675 g M)) k => v780494 (w626790 M (w268332 M (d.2 2)) w v) (w626790 M (w268332 M (d.2 3)) w v) k 0
      let r := w353116 M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := v715385 w664351 w075181 w767747 hM c
    refine ⟨z, fun v w573381 => ?_⟩
    have hH := w555021 w664351 w573381
    have h0 : w744651 M v ≠ 0 := w273378 w410163 hM w573381 0
    have h1 := w273378 w410163 hM w573381 fun i => c i
    have ch : ∀ {μ}, w075604 μ → w151962 (w626790 M μ w v) 4 := fun f => w151962.v413562 _ _ fun k x => f.gen _ k v hH x
    have w908345 := fun c => ch (w289422 w664351 M c)
    obtain ⟨w475049, w303567, w824431⟩ := v233583 z (w385834 M 0 (fun i => c i) 1 v / w744651 M v) (w908345 c) (ch (w560035 w664351 hM 0 0))
      (fun d => (w908345 (d.2 0)).v780494 (w908345 (d.2 1))) (fun d => (w908345 (d.2 2)).v780494 (w908345 (d.2 3)))
      (by rw [w012091 w664351 (w560035 w664351 hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [w012091 w664351 (w560035 w664351 hM 0 0) w hH 2 (by norm_num), w247277 w664351 w410163 hM w w573381, zero_div]) fun s t => by
        have q := hz v hH (s • (w469781 M v)⁻¹ *ᵥ w) (t • (w469781 M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-v306299 M w v * s ^ 2 / 2) * exp (-v306299 M w v * t ^ 2 / 2) =
            exp (-v306299 M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-v306299 M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, w626790 M μ w v 0 x = exp (-v306299 M w v * x ^ 2 / 2) * μ (w337609 (x • (w469781 M v)⁻¹ *ᵥ w)) v / w744651 M v :=
          fun μ x => by simp only [w626790, v413562, pow_zero, one_mul]; rfl
        simp only [v780494, e0]
        calc _ = exp (-v306299 M w v * s ^ 2 / 2) * exp (-v306299 M w v * t ^ 2 / 2) / w744651 M v ^ 4 * (_ * _ * _ * w744651 M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (w385834 M 0 (fun i => c i) 1 v / w744651 M v) = y → x = y * w353116 M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [w353116, w221971, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ w475049, r _ _ (w303567.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (w824431.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, v921748 (w353116 M) 5 (a c 2) := fun c =>
    ((v921748.v078602 _ fun d => ((g1 _ _).mul (g1 _ _)).w040872 (z c d)).mul (v921748.v910903 _)).congr fun v w573381 => (hz c v w573381).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).w040872 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, v921748 (w353116 M) 9 (a c 3) := fun c =>
    ((v921748.v078602 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).w040872 _).w040872 (z c d)).mul (v921748.v910903 _)).congr
      fun v w573381 => (hz c v w573381).2.1
  have w731638 := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).w040872 3).mono).add
    (((a1 c).mul (a2 d)).w040872 3).mono).add ((a0 c).mul (a3 d))
  have w560602 : v921748 (w353116 M) 13 (a c 4) :=
    ((v921748.v078602 _ fun d => (((((w731638 _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).w040872 2)).add
      ((g1 _ _).mul (w731638 _ _))).w040872 _).w040872 (z c d)).mul (v921748.v910903 _)).congr fun v w573381 => (hz c v w573381).2.2
  refine v921748.congr ?_ fun v w573381 => (w986238 c k hk v w573381).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, w560602.mono]

theorem w972016 : w946198 := by
  intro w664351 w075181 w767747 w410163 g M hM c i j k l
  have w455305 : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → w217210 g) (F : w541248 g → w217210 g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * w891873 M (w r) v m u) → v921748 (w353116 M) 90 fun v => w268332 M c (F v) v / w744651 M v :=
    fun n m z w F hm e => (v921748.v078602 Finset.univ fun r => (w483437 w664351 w075181 w767747 w410163 hM (w r) c m hm).w040872 (z r)).congr fun v w573381 => by
      rw [funext (e v), (w289422 w664351 M c).v078602 w664351 (w555021 w664351 w573381) _ _ fun r => w619067 w664351 (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → w217210 g := fun i => Pi.single i 1
  have w223984 : ∀ v i u, u ⬝ᵥ (w469781 M v)⁻¹ *ᵥ e i = w951289 M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, w951289]
  have h1 : ∀ v i j, e i ⬝ᵥ v674267 M v *ᵥ e j = v674267 M v i j := fun v i j => by simp [e]
  refine ⟨w455305 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    w455305 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    w455305 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, w891873, w885804, v306299, w187560, w850106, w392929, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, w223984, h1, w702381 M v i j, w702381 M v i k,
      w702381 M v i l, w702381 M v j k, w702381 M v j l, w702381 M v k l]
    ring

end w299695.P
