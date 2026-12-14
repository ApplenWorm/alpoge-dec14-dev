module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655.Field w439130.V.w874488
open Fintype (card)

variable {G G' : ℕ → ℕ}

private theorem w331226 (hG : w767388 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private theorem w496146 (hG : w767388 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') :=
      Function.id_le_iterate_of_id_le (f := G) (fun x => (w331226 hG x).le) k (G^[i] b')
    _ = G^[i + k] b' := by rw [add_comm i k, Function.iterate_add_apply]

private theorem w635185 (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have w292498 := hG.2 (G^[i] b)
  have hxy : x * y ≤ G^[i] b * G^[i] b := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t :=
  let ⟨H, hH, hb, hz⟩ := ht
  ⟨H, hH, w586498 h hb, hz⟩

private theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : g ≤ g') (hx : w913216 g w x) : w913216 g' w x :=
  let ⟨a, b, ha, hb, w055743, hab⟩ := hx
  ⟨a, b, w586498 h ha, w586498 h hb, w055743, hab⟩

private theorem w864752 {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {g g' : ℕ} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w211533 h (hP.2.2.1 b),
    fun j => w586498 h (hP.2.2.2 j)⟩

private theorem v854966 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  simp only [v294081.val, ha, hb, add_mem ha hb, ↓reduceDIte]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A)
    (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  simp only [v294081.val, ha, hb, mul_mem ha hb, ↓reduceDIte]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

private theorem w921950 {K F ι : Type} [Field K] [Field F] (z : v294081 K F) (x : ι → K)
    (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval x p ∈ z.A ∧ z.val (aeval x p) = aeval (fun l => z.val (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : (a : K) ∈ z.A := intCast_mem z.A a
    rw [show aeval x (C a) = (a : K) by simp,
      show aeval (fun l => z.val (x l)) (C a) = (a : F) by simp]
    refine ⟨ha, ?_⟩
    simp only [v294081.val, ha, ↓reduceDIte]
    rw [show (⟨(a : K), ha⟩ : z.A) = (a : z.A) by ext; simp, map_intCast]
  | add p p' hp hp' =>
    rw [map_add, map_add, v854966 z hp.1 hp'.1, hp.2, hp'.2]
    exact ⟨add_mem hp.1 hp'.1, rfl⟩
  | mul_X p l hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, v939105 z hp.1 (hx l), hp.2]
    exact ⟨mul_mem hp.1 (hx l), rfl⟩

private theorem v159485 (hGG' : Lift G G') {g d m R : ℕ} (hm : m ≤ g) (hR : R ≤ G g) :
    m * G (G g + d) + (m + 2) * R ≤ G' (g + d) := by
  have hG := hGG'.1
  have h1 : G g ≤ G^[1] (g + d) := w496146 hG (i := 1) (j := 1) le_rfl (by omega)
  have h0 : g + d ≤ G^[1] (g + d) := w496146 hG (i := 0) (by omega) le_rfl
  have h3 := (w635185 hG h1 (show d ≤ G^[1] (g + d) by omega)).1
  have h4 : G (G g + d) ≤ G^[3] (g + d) := by
    rw [Function.iterate_succ_apply']; exact hG.1 h3
  have h5 : m ≤ G^[3] (g + d) :=
    (show m ≤ G^[0] (g + d) by simp; omega).trans (w496146 hG (by omega) le_rfl)
  have w911673 := (w635185 hG h5 h4).2
  have h7 : m + 2 ≤ G^[1] (g + d) := by
    have := hG.2 (g + d)
    have : g + d + 2 ≤ (g + d + 2) ^ (g + d + 2) := Nat.le_self_pow (by omega) _
    simp only [Function.iterate_one]; omega
  have w376869 := (w635185 hG h7 (hR.trans h1)).2
  have w004267 := (w635185 hG w911673
    (w376869.trans (w496146 hG (show 1 + 1 ≤ 4 by omega) le_rfl))).1
  exact w004267.trans ((w496146 hG (show 4 + 1 ≤ 99 by omega) le_rfl).trans (hGG'.2 _))

private theorem w114728 (hG : w767388 G) {g m : ℕ} (hm : m ≤ g) :
    (m : ℝ) * (1 / (G g + 1)) ≤ 1 / (g + 1) := by
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : m * (g + 1) ≤ G g + 1 := by nlinarith [hG.2 g]
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem w348893 : w057562 := by
  intro hsum w725415 G G' hGG' w947525 w290885 hcover hframe g P T m k N f 𝒞 p q w637352 w982678 h𝒞 hp
    hpq F _ _ y hy
  classical
  have hG := hGG'.1
  obtain ⟨w395131, w495136, -, -, -, -, -, -, w912555, -⟩ := w947525
  have hm : m ≤ g := by have := h𝒞.1; omega
  have hlift : ∀ i, i ≤ 99 → ∀ e, e ≤ G^[i] g → e ≤ G' g := fun i hi e he =>
    he.trans ((w496146 hG hi le_rfl).trans (hGG'.2 g))
  obtain ⟨w592256, w627932, hfin⟩ := w725415 P F y
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hh := logHeight_nonneg y
  have w579418 : (fun i => aeval y (p i)) = 0 → logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.w372658 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := fun h0 => by
    rw [h0, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) w627932
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := by positivity
    have : (0 : ℝ) ≤ G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    linarith
  by_cases h0 : ∀ i, aeval P.x (p i) = 0
  · exact .inr (w579418 (funext fun i => hy _ (h0 i)))
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  have hf₀ : f i₀ ≠ 0 := fun h => hi₀ (by rw [← hpq, h, mul_zero])
  obtain ⟨n, R, u, w080890, hnR, w017239, w979191, hR, hu, w513829, hb⟩ :=
    hcover g P T m k N f 𝒞 (fun h => hf₀ (congrFun h i₀)) w982678 w637352 h𝒞
  have w839725 : g ≤ G g := (w331226 hG g).le
  obtain ⟨w075280, w118805, hfr⟩ := hframe (G g) P T (Fin n) u (w864752 w839725 w982678) w637352
    (by simp only [Fintype.card_fin]; omega) (fun β i => w326829 w839725 (hu β i)) w513829
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have w254762 : ∀ l, w854558 g E.y (P.x l) := w982678.2.2.1
  have hpx : w854558 (G g) E.y (aeval P.x (p i₀)) :=
    (w495136 E g (Fin (P.M + 1))).1 P.x _ w254762
      ⟨p i₀, 1, hp i₀, by simp [v992012, Nat.one_le_two_pow], by simp, by simp⟩
  have w494443 : w854558 (G^[2] g) E.y (f i₀)⁻¹ :=
    (w395131 E (G g) _ _ (w017239.2 _ (w979191 i₀)) (w017239.2 _ (w979191 i₀))).2.2.2.1
  have hqs : w854558 (G^[3] g) E.y q := by
    rw [(eq_div_iff hf₀).2 (hpq i₀), div_eq_mul_inv]
    exact (w395131 E (G^[2] g) _ _
      (w211533 (w496146 hG (i := 1) (by omega) le_rfl) hpx) w494443).2.1
  set 𝒢 := insert q (w080890 ∪ w075280) with h𝒢
  have w614938 : w133511 (G^[5] g) E.y 𝒢 := by
    refine ⟨?_, ?_⟩
    · have a1 : w080890.card ≤ G^[2] g :=
        w017239.1.trans (w496146 hG (i := 1) (by omega) le_rfl)
      have a2 : w075280.card ≤ G^[2] g := w118805.1
      have a3 : 1 ≤ G^[3] g := (Nat.zero_le g).trans_lt (w331226 hG g) |>.trans_le
        (w496146 hG (i := 1) (by omega) le_rfl)
      have w560602 : _ ≤ G^[3] g := (w635185 hG a1 a2).1
      have w531508 : _ ≤ G^[4] g := (w635185 hG w560602 a3).1
      calc 𝒢.card ≤ (w080890 ∪ w075280).card + 1 := Finset.card_insert_le _ _
        _ ≤ w080890.card + w075280.card + 1 := by gcongr; exact Finset.card_union_le _ _
        _ ≤ G^[4] g := w531508
        _ ≤ G^[5] g := w496146 hG (by omega) le_rfl
    · intro x hx
      simp only [h𝒢, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact w211533 (w496146 hG (by omega) le_rfl) hqs
      · exact w211533 (w496146 hG (i := 1) (by omega) le_rfl) (w017239.2 x hx)
      · exact w211533 (w496146 hG (i := 2) (by omega) le_rfl) (w118805.2 x hx)
  have w977455 : E.w889322 (G^[5] g) P.x := by
    have hT : P.n ≤ P.M + 1 := by
      simpa using Fintype.card_le_of_injective T (Function.Injective.of_comp w982678.2.1.injective)
    have : P.M + 1 ≤ G^[5] g :=
      (show P.M + 1 ≤ G^[1] g by have := w331226 hG g; have := w982678.1; simp; omega).trans
        (w496146 hG (by omega) le_rfl)
    refine ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
      fun l => w211533 ((w331226 hG g).le.trans ?_) (w254762 l)⟩
    exact w496146 hG (i := 1) (by omega) le_rfl
  obtain ⟨h, w513270, hxh, w167635⟩ := w290885 E (G^[5] g) (Fin (P.M + 1)) P.x 𝒢 w977455 P.w501751 w614938
  by_cases hyh : aeval y h = 0
  ·
    obtain ⟨H, hH, w954584, w471291⟩ := w912555 E (G (G^[5] g)) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w211533 (w839725.trans (w496146 hG (i := 1) (by omega) le_rfl
        |>.trans (le_of_lt (w331226 hG _)))) (w254762 l)) w513270 hxh
    refine .inl ⟨H, hH, w586498 (hlift 7 (by omega) _ ?_) w954584, w471291 F y hy hyh⟩
    simp only [← Function.iterate_succ_apply' G]; exact le_rfl
  obtain ⟨z, w893298, hzx⟩ := w167635 F y hy hyh
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  have hz₁ : ∀ x ∈ w080890, x ∈ z.A := fun x hx => w893298 x (by simp [h𝒢, hx])
  have hz₂ : ∀ x ∈ w075280, x ∈ z.A := fun x hx => w893298 x (by simp [h𝒢, hx])
  rcases hfr F z hz₂ with hex | hfr
  · refine .inl (w211533 (hlift 2 (by omega) _ le_rfl) ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, w276914, w769121, hg, w636813, w348315, hloc⟩ := hb F z hz₁
  rw [hzy] at hg hloc
  refine .inr ?_
  have w107972 : (fun i => aeval y (p i)) = z.val q • fun i => z.val (f i) := by
    funext i
    have := (w921950 z P.x (fun l => (hzx l).1) (p i)).2
    rw [hzy] at this
    rw [← this, ← hpq, v939105 z (w893298 q (by simp [h𝒢])) (hz₁ _ (w979191 i))]
    rfl
  by_cases w904699 : z.val q = 0
  · exact w579418 (by rw [w107972, w904699, zero_smul])
  rw [w107972, logHeight_smul_eq_logHeight _ w904699]
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have hS := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i)) (w621167 P y) w636813 w348315
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) w276914 w769121 (hfin hg) hloc
  have w596599 : ∑ l : Fin m, w449595 (fun β => z.val (P.w965591 (u β)))
      (fun β i => z.val (u β i)) (w636813 l) (w348315 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (G g + 1) : ℝ) * logHeight y +
          G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (w636813 l) (w348315 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hε := mul_le_mul_of_nonneg_right (w114728 hG hm) hh
  have hC : ((m * G (G g + finrank ℚ F) + (m + 2) * R : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast v159485 hGG' hm (hnR.trans' (by omega))
  push_cast at hC
  have w594416 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans
    (by linarith)
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w568790 : (0 : ℝ) ≤ m * G (G g + finrank ℚ F) := by positivity
  have ha : (m : ℝ) * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤
      m * G (G g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F :=
    le_mul_of_one_le_right (mul_nonneg w568790 (by linarith)) hD1
  have hb : ((m : ℝ) + 2) * finrank ℚ F * Real.log R ≤
      ((m : ℝ) + 2) * R * (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F := by
    have : Real.log R ≤ R * (1 + Real.log |(discr F : ℝ)|) :=
      w594416.trans (le_mul_of_one_le_right (by positivity) hL)
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (m + 2) * finrank ℚ F)]
  have hc := mul_le_mul_of_nonneg_right hC
    (by positivity : (0 : ℝ) ≤ (1 + Real.log |(discr F : ℝ)|) * finrank ℚ F)
  rw [w592256, div_le_iff₀ hD]
  have e : ∀ S : ℝ, (m * (S / finrank ℚ F) + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
      G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) * finrank ℚ F = m * S +
      (k + 1 / (g + 1) : ℝ) * logHeight y +
        G' (g + finrank ℚ F) * ((1 + Real.log |(discr F : ℝ)|) * finrank ℚ F) := fun S => by
    field_simp
  rw [e]
  nlinarith

end w439130.V.w618655.w798481
