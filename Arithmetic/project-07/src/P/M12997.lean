module
public import P.M34581

@[expose] public section

noncomputable section
namespace w439130.V.w618655.w798481
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655.Field w439130.V.w874488
open Fintype (card)

namespace w557829

theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : v992012 g p) :
    v992012 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, w586498 h hb, hz⟩

theorem w968506 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

theorem w326829 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : w913216 g w x) : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, w586498 h ha, w586498 h hb, h0, he⟩

theorem w864752 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : w260337 g P T) : w260337 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => w968506 h (hP.2.2.1 b), fun j => w586498 h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem w188650 (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem w496146 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (w188650 hG x)) c _

theorem v312080 (hG : w767388 G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem v073861 (hG : w767388 G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem w522362 (hG : w767388 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem w557432 (z : v294081 K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [v294081.val, h]

theorem v939105 (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w557432 z ha, w557432 z hb, w557432 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem w958761 {ι : Type} (z : v294081 K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (w557432 z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, w557432 z (aeval w' p).2]
  exact h2

end Points

theorem w576334 {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have w573381 : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [w573381, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [w573381, logHeight_smul_eq_logHeight w hc]

theorem w441119 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w785592 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (w875129 : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have w579870 : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have w463900 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have w221876 : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left w463900 (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) w221876) (mul_nonneg hL w579870.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ w579870.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ w579870]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem w085190 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R w807418, m ≤ g → R ≤ G g → m * G (G g + w807418) + (m + 2) * R ≤ G' (g + w807418)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (w496146 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := w496146 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (w522362 hG h1 le_rfl).1
    exact (v073861 hG (v073861 hG h2)).trans (top 5 g (by norm_num))
  · intro m R w807418 hm hR
    set b := g + w807418
    have hg : g ≤ G^[0] b := Nat.le_add_right g w807418
    have hdn : w807418 ≤ G^[1] b := (Nat.le_add_left w807418 g).trans (w496146 hG (Nat.zero_le 1) b)
    have w048693 : G g ≤ G^[1] b := v073861 hG hg
    have h2 : G g + w807418 ≤ G^[2] b := (w522362 hG w048693 hdn).1
    have h3 : G (G g + w807418) ≤ G^[3] b := v073861 hG h2
    have w078760 : m ≤ G^[3] b := (hm.trans hg).trans (w496146 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + w807418) ≤ G^[4] b := (w522362 hG w078760 h3).2
    have w304552 : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (w188650 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (w522362 hG w304552 (hR.trans w048693)).2.trans (w496146 hG (by norm_num) b)
    exact (w522362 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem w726627 {G' : ℕ → ℕ} (w395855 : w919304) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : w440010 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have w579418 : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [w579418, logHeight_zero, zero_div]
  have := (w395855 P F y).2.1
  have := logHeight_nonneg y
  have := w441119 F
  positivity

end w557829

open w557829 in
theorem w348893 : w057562 := by
  classical
  intro w105017 w395855 G G' hL w080602 w694869 w667848 w386317 g P T m k N f 𝒞 p q w241891 w982678 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, w924906, w604278⟩ := w085190 hL g
  by_cases hf : f = 0
  · exact Or.inr (w726627 w395855 hf hpq F y hy)
  obtain ⟨n, R, u, w080890, hnR, w642618, w774396, hR, hu, w513829, w335891⟩ := w667848 g P T m k N f 𝒞 hf w982678 w241891 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (w188650 hG g)
  obtain ⟨w075280, w887203, w748577⟩ := w386317 (G g) P T (Fin n) u (w864752 hg₁ w982678) w241891
    (by rw [Fintype.card_fin]; omega) (fun β i => w326829 hg₁ (hu β i)) w513829
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have w633919 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (w188650 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (w982678.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := w982678.1; have := w188650 hG g; omega
  have w977455 : E.w889322 (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => w968506 (by omega) (w982678.2.2.1 l)⟩
  have w614938 : w133511 (G g + G (G g)) E.y (w080890 ∪ w075280) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add w642618.1 w887203.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact w968506 (by omega) (w642618.2 a ha)
    · exact w968506 (by omega) (w887203.2 a ha)
  obtain ⟨h, w659220, w767044, w835553⟩ := w694869 E _ (Fin (P.M + 1)) P.x (w080890 ∪ w075280) w977455 P.w501751 w614938
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, w152520, w252779, w387121⟩ := w080602.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => w968506 ((hg₁.trans w633919).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (w188650 hG _)))) (w982678.2.2.1 l)) w659220 w767044
    exact Or.inl ⟨H, w152520, w586498 hb2 w252779, w387121 F y hy hyh⟩
  obtain ⟨z, w893298, hzx⟩ := w835553 F y hy hyh
  have w107972 : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases w748577 F z (fun a ha => w893298 a (Finset.mem_union_right _ ha)) with hE | w875129
  · refine Or.inl (w211533 hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, w276914, w769121, w101753, w636813, w348315, w493937⟩ := w335891 F z (fun a ha => w893298 a (Finset.mem_union_left _ ha))
  rw [w107972] at w493937 w101753
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := w105017 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ w636813 w348315 hR hfz hy0 w276914 w769121
    ((w395855 P F y).2.2 w101753) w493937
  have hmem : ∀ i, f i ∈ z.A := fun i => w893298 _ (Finset.mem_union_left _ (w774396 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine w576334 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := w958761 z P.x hxA (p i)
    have hj := w958761 z P.x hxA (p j)
    rw [w107972] at hi hj
    rw [← hi.2, ← hj.2, ← v939105 z hi.1 (hmem j), ← v939105 z hj.1 (hmem i), hK]
  have w268779 : ∑ l : Fin m, w449595 (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i)) (w636813 l)
      (w348315 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => w875129 (w636813 l) (w348315 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, w107972] at this
    exact_mod_cast this
  rw [(w395855 P F y).1]
  exact w785592 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (w441119 F) hR
    (by positivity) hpf hS w268779 (by exact_mod_cast w604278 m (by have := hCB.1; omega))
    (by exact_mod_cast w924906 m R _ (by have := hCB.1; omega) (by omega))
end w439130.V.w618655.w798481
