module
public import P.M15198
public import P.M48670

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)

theorem w907474 {s : Sc} {𝒮 : w889322 A n C₀ s} {j : ℕ} {B : w852595 s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : v010282 d 𝒮 B G ε D) (hε : ε ≤ ε') : v010282 d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem w786642 {s : Sc} (hs : w885911 s) {𝒮 : w889322 A n C₀ s} {j : ℕ} {B : w852595 s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : v750023 d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    v750023 d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.w885716.le
  exact ⟨h.rat.mono hR hD, h.w194650, h.shadow.mono hε fun _ ⟨yo, sh, range, w305471⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, w305471.trans hl⟩⟩

theorem w628469 {s : Sc} {p : Nat.Primes} (S : w379801 (p := p) (A.res p) n s.lam s.v066965) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (w131897 → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (w305471 : dist y (S.v133105 (yo B.X)) ≤ δ)
    (lift : ∀ E, w648824 s E (w136914 B.Y) → dist G (S.v133105 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ w999028 s.v066965 s.lam • G)) (y ⊞₂ w999028 s.v066965 s.lam • G) ≤ e) :
    w949109 S.T s j (e + 2 * δ + 2 * (w999028 s.v066965 s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have w918499 := B.w405995 hq hq'
  obtain ⟨k, hk⟩ := conj' w918499.1 hXY.1 fun c => (w918499.2 c).trans (hXY.2 c).symm
  obtain rfl : w205776 k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : w205776 k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, w205776 k E₁ = E := ⟨_, w099624 k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, w205776 (B.g p) E₂ = E₁ := ⟨_, w099624 _ E₁⟩
  have uXY := w250976.1 w918499
  have w071976 : w648824 s (w205776 (B.g p) E₂) (w136914 B.Y) := by
    have h := hE.w205776 (w138557 (uXY.2.1.w205776 k).1) k⁻¹
    rwa [show w205776 k⁻¹ (w136914 (w205776 k B.Y)) = w136914 (w205776 k⁻¹ (w205776 k B.Y)) from rfl, w455801,
      w455801] at h
  have w088803 : w648824 s E₂ (w136914 B.Y) := by
    have h := w071976.w205776 (w138557 uXY.2.1.1) (B.g p)⁻¹
    have hY : w205776 (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (w205776 (B.g p)⁻¹) (B.w188252 p)).symm.trans (w455801 _ _)
    rwa [show w205776 (B.g p)⁻¹ (w136914 B.Y) = w136914 (w205776 (B.g p)⁻¹ B.Y) from rfl, hY, w455801] at h
  have w097961 := (S.T.w907751 j hj).eqv
  set c := w999028 s.v066965 s.lam
  set g := B.g p
  set a := S.v133105 (yo B.X)
  set b := S.v133105 (S.T.G j E₂)
  have hb : S.v133105 (S.T.G j (w205776 g E₂)) = g • b := by rw [← w097961 g E₂ w088803.1, S.w787094]
  have hshift : v156606 (w205776 k B.X) (fun ω => (p : ℤ) * w136914 (w205776 k B.Y) ω) = w205776 k (w205776 g B.X) := by
    rw [B.w315688]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.w205776 g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← w097961 k _ w071976.1,
          ← smul_comm k c, ← w497732, ← w497732, _root_.dist_smul, ← S.w739804, S.w046540, S.w046540,
          S.w460046, S.w787094, hb, ← smul_comm g c, ← w497732]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (w933315 y (c • G) a (c • w)).trans ?_
        rw [w903466.v039638]
        exact add_le_add w305471 (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ w088803)
      have two := side (g • b) (hb ▸ lift _ w071976)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem w443008 : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : w852595 s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), v010282 d 𝒮 B G ε' D' →
    v750023 d 𝒮 B y R D ε → w492574 B y G ς e →
    w953472 (ε + ε' + ς) fun p => ∃ yo, w681938 (𝒮 p).T j (ε * s.lam) yo ∧
      w949109 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.v115716 n C₀ (ex n j)) yo ∧
      dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [w803629, w348425 n h₀] with s hs w059889 𝒮 j hj B G y R D D' ε ε' ς e w474631 st mv
  refine (st.shadow.v873474 w474631.lift).v873474 mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, w305471⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, w636585⟩ := w059889 (ex n j) B.w369714 (w503898 n j) p
  have := (lift E₀ w636585).trans' dist_nonneg
  refine ⟨yo, sh, (w628469 (𝒮 p) (s.w361384 _ _ _) (s.w361384 _ _ _) B hj.le sh.eqv w305471 lift
    move).mono (by nlinarith [hs.w521046]), w305471⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in v620471,
    ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n → ∀ (B : w852595 s n C₀ j) (G : A.M.F),
    v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) → ∃ y, v750023 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.w485201 b) ∧
      w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1) := by
  obtain ⟨a₁, w424931⟩ := w744846 hA h₀ (3 * b + 4)
  obtain ⟨a₂, w313712⟩ := v122109 hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := w424931 c
  obtain ⟨C₂, hC₂⟩ := w313712 c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, w803629, w861565 12 (2 * b + 3), w687751 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl w513829 𝒮 j hj B G hG
  have w308160 := hs.w885716
  have ht := hs.w162176
  have e₁ := hs.w317451 (3 * b + 4)
  have e₂ := hs.w317451 (2 * b)
  obtain ⟨P, hP, hPl, w462405, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.w485201 (2 * b) ∧ 4 * P * s.w485201 (3 * b + 4) ≤ s.w485201 b := by
    have h := hs.w318629 (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.w485201 (2 * b) = 1 := by simpa [Sc.w485201] using hs.w318629 (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.w644248 (show b < b + 2 by omega), hs.w317451 (b + 2)]⟩
  obtain ⟨M, w116257, w518073⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have w483221 : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.w485201 (3 * b + 4) ≤ s.w485201 b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans w518073
    have w425870 : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right w425870 (by positivity)
    have := hs.w720961 (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.w641148]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := w767399 (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => v750023 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.w485201 (3 * b + 4))) (N := fun y : A.M.F => w225675 y ^ 2)
    (w767388 := fun y => w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1))
    (κ := s.w485201 (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos w308160 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (w907474 hG (hs.w841343 (le_max_right a₁ a₂)))
      exact ⟨y, w786642 hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (w603083 _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := w483221 i hi.le
      obtain ⟨y', Ψ, -, hy', hn', w495259⟩ := hst 𝒮 j hj B G y _ _ _
        (w907474 hG (hs.w841343 (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.w952470 hb]) (by nlinarith [w603083 y, mul_pos ht w308160])
      by_cases small : Ψ ≤ (s.w485201 b * s.lam) ^ 2
      · refine .inl (w495259.mono (hs.w841343 (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.w317451 b) w308160).le)]
      refine .inr ⟨y', w786642 hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.w644248 (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have w779527 : (s.w485201 b * s.lam) ^ 2 = s.w485201 (2 * b) * s.lam ^ 2 := by unfold Sc.w485201; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := w483221 i hi.le
  exact ⟨y, w786642 hs hy hR hD hE, good⟩

theorem v224196 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, w647204 d n C₀ j a c → v033979 d n C₀ j a' C' := by
  obtain ⟨a₀, w571671⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (w571671 c).imp fun C' hC' hS => ?_
  filter_upwards [w474631 h₀ hS, hC', w443008 (d := d) h₀, w803629, w861565 10 a']
    with s w577284 w571671 hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := w577284 𝒮
  obtain ⟨y, hy, w495259⟩ := w571671 𝒮 j hj B G (w907474 hG (hs.w841343 (le_max_left _ _)))
  have w308160 := hs.w885716
  have w715732 : 100 * (s.w485201 (a' + 1) * s.lam) ≤ s.w485201 a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.w086418 a') w308160.le
    linarith
  have w754179 : 10 ≤ s.w485201 a' * s.lam := by
    have h1 : s.w485201 a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.w485201] using hs.w318629 a' 0
    nlinarith [hs.w317451 a']
  have hxl : s.w485201 (a' + 1) * s.lam ≤ s.w485201 a' * s.lam := by nlinarith [hs.w317451 (a' + 1)]
  refine ⟨B.w688841, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy w495259).mono ?_
    fun p ⟨yo, sh, w443008, w305471⟩ => ⟨yo, sh.mono hxl, w443008.mono ?_, w305471.trans hxl⟩⟩
  · linarith [hs.w086418 a', hs.w841343 (le_max_right a₀ (a' + 1)), hs.w317451 (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.w841343 (le_max_right a₀ (a' + 1))) w308160.le]

end w357961.w080701.v887503
