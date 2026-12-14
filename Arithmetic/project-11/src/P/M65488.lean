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
    (h : v010282 d 𝒮 B G ε D) (hε : ε ≤ ε') : v010282 d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem w786642 {s : Sc} (hs : w885911 s) {𝒮 : w889322 A n C₀ s} {j : ℕ} {B : w852595 s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : v750023 d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    v750023 d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.w885716.le
  ⟨h.rat.mono hR hD, h.w194650, h.shadow.mono hε fun _ ⟨yo, sh, range, w305471⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, w305471.trans hl⟩⟩

theorem w628469 {s : Sc} {p : Nat.Primes} (S : w379801 (p := p) (A.res p) n s.lam s.v066965) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (w131897 → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (w305471 : dist y (S.v133105 (yo B.X)) ≤ δ)
    (lift : ∀ E, w648824 s E (w136914 B.Y) → dist G (S.v133105 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ w999028 s.v066965 s.lam • G)) (y ⊞₂ w999028 s.v066965 s.lam • G) ≤ e) :
    w949109 S.T s j (e + 2 * δ + 2 * (w999028 s.v066965 s.lam * ε)) q' yo := by
  set ϱ := w999028 s.v066965 s.lam
  have hX := w256805 hq B.w688841
  have hY := w138557 (w256805 hq' B.w369714).1
  have close : ∀ E, w648824 s E (w136914 B.Y) → dist (y ⊞₂ ϱ • G) (S.v133105 (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.w046540, S.w460046]
    refine (w933315 _ _ _ _).trans (add_le_add w305471 ?_)
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, w648824 s E (w136914 B.Y) → dist (yo (w205776 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have w745764 : w648824 s (w205776 (B.g p)⁻¹ E) (w136914 B.Y) := by
      have := hE.w205776 hY (B.g p)⁻¹
      rwa [show w205776 (B.g p)⁻¹ (w136914 B.Y) = w136914 B.Y from
        congrArg w136914 ((congrArg (w205776 (B.g p)⁻¹) (B.w188252 p).symm).trans (w455801 _ _))] at this
    have w043798 : yo (w205776 (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (w205776 (B.g p)⁻¹ E)) := by
      rw [w497732, smul_comm, eqv _ _ hX, (S.T.w907751 j hj).eqv _ _ w745764.1, w099624]
    have h₁ := close _ w745764
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [w043798, ← S.w739804, S.w787094]
    linarith [close E hE, dist_triangle4 (B.g p • S.v133105 (yo B.X ⊞₂ ϱ • S.T.G j (w205776 (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.v133105 (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.w405995 hq hq').1 hXY.1 fun c => ((B.w405995 hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = w205776 g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = w205776 g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have w745764 : w648824 s (w205776 g⁻¹ E) (w136914 B.Y) := w455801 g (w136914 B.Y) ▸ hE.w205776 (hY.w205776 g) g⁻¹
  have shift : (v156606 (w205776 g B.X) fun ω => (p : ℕ) * w136914 (w205776 g B.Y) ω) = w205776 g (w205776 (B.g p) B.X) := by
    rw [B.w315688]
    rfl
  have := box _ w745764
  rwa [← dist_smul g, w497732, w497732, smul_comm, eqv _ _ hX, eqv _ _ (hX.w205776 _), (S.T.w907751 j hj).eqv _ _ w745764.1,
    w099624, ← shift] at this

include h₀
theorem w443008 : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n → ∀ (B : w852595 s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), v010282 d 𝒮 B G ε' D' → v750023 d 𝒮 B y R D ε → w492574 B y G ς e →
    w953472 (ε + ε' + ς) fun p => ∃ yo, w681938 (𝒮 p).T j (ε * s.lam) yo ∧
      w949109 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.v115716 n C₀ (ex n j)) yo ∧
      dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [w803629, w348425 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.v873474 hG.lift).v873474 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, w305471⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.w369714 (w503898 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.w521046 (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (w628469 (𝒮 p) (s.w361384 n C₀ _) (s.w361384 n C₀ _) B hj.le sh.eqv w305471 lift move).mono
    (by linarith), w305471⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : w852595 s n C₀ j) (G : A.M.F), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) →
    ∃ y, v750023 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.w485201 b) ∧ w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1) := by
  obtain ⟨a₁, w313712⟩ := v122109 (n := n) hA h₀ (b + (2 * b + 3))
  obtain ⟨a₂, w424931⟩ := w744846 (n := n) hA h₀ (b + (2 * b + 3))
  refine ⟨a₁ + a₂, fun c => ?_⟩
  obtain ⟨C₁, w313712⟩ := w313712 c
  obtain ⟨C₂, w424931⟩ := w424931 c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [w803629, w313712, w424931, w861565 1 (2 * b + 3), w687751 1 (C₁ + C₂ + 2)]
    with s hs w313712 w424931 w605702 w513829 𝒮 j hj B G hG
  set ε := s.w485201 (b + (2 * b + 3)) with hε
  have hl := hs.w885716
  have ht := hs.t
  have hε0 : 0 < ε := hs.w317451 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have w462571 : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have w440388 : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have w219237 : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have w483221 : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.w485201 b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) w219237
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.w318629 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.w165315 (show 2 < 3 by omega), hs.v523752 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.w720961 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.w485201 b ^ 2 = s.w485201 (2 * b) := by rw [Sc.w485201, Sc.w485201, ← pow_mul, mul_comm]
  refine (w767399 (M := M) (N := fun y => w225675 y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.w485201 (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => v750023 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (w767388 := fun y => w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1))
    (by have := hs.w317451 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, w786642 hs hy (w483221 i hi).1 (w483221 i hi).2.1 (w483221 i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.w485201 (2 * b) = s.t ^ 2 := by
      have := hs.w318629 (2 * b) 0
      rw [zero_add, Sc.w485201, Sc.w485201, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.w485201, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right w440388 (half_pos (mul_pos (hs.w317451 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, w254702⟩ := w313712 𝒮 j hj B G (w907474 hG (hs.w841343 (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (w603083 _) w254702 2⟩
  · intro i hi y hy w254702
    obtain ⟨hR, hD, he⟩ := w483221 i hi
    have w929615 : w225675 y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' w254702 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', w517091, move⟩ := w424931 𝒮 j hj B G y _ _ _ (w907474 hG (hs.w841343 (by omega))) hy hR
      (by linarith) (by linarith [hs.w952470 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.w485201 b * s.lam) ^ 2) with small | w865349
    · have : √Ψ ≤ s.w485201 b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.w317451 b) hl).le, small⟩
      exact .inl (w953472.mono move (hs.w841343 (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', w786642 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at w865349
      linarith [mul_le_mul_of_nonneg_right (hs.w644248 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]

theorem v224196 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, w647204 d n C₀ j a c → v033979 d n C₀ j a' C' := by
  obtain ⟨a, w571671⟩ := iterate (n := n) hA h₀ (a' + 1) a'.succ_pos
  refine ⟨a + (a' + 1), fun c => ?_⟩
  obtain ⟨C', w571671⟩ := w571671 c
  refine ⟨C', fun h => ?_⟩
  filter_upwards [w803629, w474631 h₀ h, w571671, w443008 (d := d) (n := n) h₀, w825825 (a' + 1)]
    with s hs w577284 w571671 hper one 𝒮
  obtain ⟨B, G, hG⟩ := w577284 𝒮
  obtain ⟨y, hy, move⟩ := w571671 𝒮 j hj B G (w907474 hG (hs.w841343 (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.w086418 a') hs.w885716.le
  refine ⟨B.w688841, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (w907474 hG (hs.w841343 (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.w086418 a', hs.w317451 (a' + 1)]) fun p ⟨yo, sh, hp, w305471⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), w305471.trans (by linarith)⟩⟩

end w357961.w080701.v887503
