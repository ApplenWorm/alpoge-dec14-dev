import P.M33156
import P.M12997

noncomputable section
namespace w439130.v819083.w161328
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w618655.w798481 w439130.V.v817492 w439130.w906888
open w439130.V.w874488 (w739761 w919304 v748001)

private theorem w785592 {m k g R : ℕ} {hp H S FS d E T : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hR : 0 < R) (hm : m ≤ g)
    (hsum : hp ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (w875129 : FS ≤ m * ((1 / (g + 1) ^ 2 : ℝ) * H + d * E)) (hT : m * E + (m + 2) * R ≤ T) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T := by
  have w579870 : 0 < d := by linarith
  have hm' : (m : ℝ) ≤ g := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g + 1) ^ 2 : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hg, one_mul]
    nlinarith
  have w463900 : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have h2 : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
    mul_le_mul_of_nonneg_left w463900 (by positivity)
  have h3 : ((m : ℝ) * E + (m + 2) * R) * d ≤ T * d := mul_le_mul_of_nonneg_right hT w579870.le
  rw [div_le_iff₀ w579870]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + T) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + T * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

theorem w964941 (hsum : w739761) (w725415 : w919304) {a : ℕ} {G E : ℕ → ℕ} {C g : ℕ}
    (w717890 : w812605 a G) (hBC : w188191 G) (w653367 : w090191 E G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ} {f : Fin N → P.K} {𝒞 : v748001 P m k f}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {s : P.K} (w637352 : w360299 P T) (w982678 : w260337 g P T)
    (h𝒞 : w855163 g 𝒞) (hps : ∀ i, s * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F]
    {y : Fin (P.M + 1) → F} (hy : w440010 P.x y) (ha : P.M + 1 ≤ a) (w839725 : g ≤ G g) (w633919 : G (G g) ≤ C)
    (w355375 : E g ≤ C) (w819175 : 0 ≤ v088870 C F)
    (hC : ∀ R : ℕ, R ≤ 2 ^ G g → (m : ℝ) * v088870 (E g) F + (m + 2) * R ≤ v088870 C F) :
    w536890 C (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.w372658 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + v088870 C F := by
  classical
  have hm : m ≤ g := by have := h𝒞.1; omega
  have w236722 := w725415 P F y
  have hh := logHeight_nonneg y
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  by_cases hf : f = 0
  ·
    refine .inr ?_
    have w579418 : (fun i => aeval y (p i)) = 0 := by
      funext i
      exact hy _ (by rw [← hps i, hf, Pi.zero_apply, mul_zero])
    rw [w579418, logHeight_zero, zero_div]
    have := mul_nonneg (Nat.cast_nonneg m) w236722.2.1
    have : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) :=
      mul_nonneg (by positivity) (div_nonneg hh (by linarith))
    linarith
  rcases w717890 (G g) P T ha (w439130.V.w618655.w798481.w557829.w864752 w839725 w982678) F y hy with hex | ⟨z, w500641, hzx⟩
  · exact .inl (w439130.V.w618655.w798481.w557829.w211533 w633919 hex)
  have hzy : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  obtain ⟨n, R, u, hn, w043364, w606310, hR, hu, w513829, hb⟩ := hBC g P T m k N f 𝒞 hf w982678 w637352 h𝒞
  rcases w653367 g P T (Fin n) u w982678 w637352 (by simpa using hn) hu w513829 F z w500641 with hex | hfr
  · refine .inl (w439130.V.w618655.w798481.w557829.w211533 w355375 ?_)
    rwa [show (fun i => z.val (P.x (T i))) = y ∘ T from funext fun i => (hzx (T i)).2] at hex
  obtain ⟨hy0, w276914, w769121, hg, w636813, w348315, hloc⟩ := hb F z w500641
  rw [hzy] at hg hloc
  refine .inr ?_
  have hfA : ∀ i, f i ∈ z.A := fun i => w500641 _ (w606310 i)
  have w840784 : ∀ i, aeval P.x (p i) ∈ z.A ∧ z.val (aeval P.x (p i)) = aeval y (p i) := fun i => by
    have := w439130.V.w618655.w798481.w557829.w958761 z P.x (fun l => (hzx l).1) (p i)
    rw [hzy] at this
    exact this
  have w168253 : ∀ i j, aeval y (p i) * z.val (f j) = aeval y (p j) * z.val (f i) := fun i j => by
    have e : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by rw [← hps i, ← hps j]; ring
    have := congrArg z.val e
    rwa [w439130.V.w618655.w798481.w557829.v939105 z (w840784 i).1 (hfA j),
      w439130.V.w618655.w798481.w557829.v939105 z (w840784 j).1 (hfA i), (w840784 i).2, (w840784 j).2] at this
  have hpf := w439130.V.w618655.w798481.w557829.w576334 hy0 w168253
  have hy1 : y 0 = 1 := by
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simpa [sub_eq_zero] using this
  have w105017 := hsum F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i)) y
    (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i)) (w874488.w621167 P y) w636813 w348315
    hR hy0 (fun h => one_ne_zero (hy1.symm.trans (congrFun h 0))) w276914 w769121 (w236722.2.2 hg) hloc
  have w596599 : ∑ l : Fin m, w449595 (fun β => z.val (P.w965591 (u β)))
      (fun β i => z.val (u β i)) (w636813 l) (w348315 l) ≤
        m * ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * v088870 (E g) F) := by
    calc _ ≤ ∑ _l : Fin m, ((1 / (g + 1) ^ 2 : ℝ) * logHeight y + finrank ℚ F * v088870 (E g) F) :=
          Finset.sum_le_sum fun l _ => by simpa [hzy] using hfr (w636813 l) (w348315 l)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [w236722.1]
  exact w785592 hd hh hR hm (hpf.trans w105017) w596599 (hC R w043364)

end w439130.v819083.w161328
