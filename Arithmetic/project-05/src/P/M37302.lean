module
public import P.M15198
public import P.M88908
import P.M78089
public import P.M50171
public import P.M50070
public import P.M95535
public import P.M34938

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.v395425 {j : ℕ} (hj : j < n) (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : 7 * a' + 17 ≤ w439130.w181769.v080436.al) :
    ∃ a : ℕ, a = 9 * a' + 20 ∧ (∀ c : ℕ, c + 193 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 192 ∧ (w439130.w181769.v033979 d n C₀ j a c → w439130.w181769.v599322 d n C₀ j a' C')) := by
  obtain ⟨r, a₁, w382823, w104022, hloc⟩ := w439130.w181769.w490908 n h₀ (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2 + r, by omega, fun c w297025 => ?_⟩
  obtain ⟨C', w052863, w562577⟩ := w439130.w181769.w819135 (n := n) hA h₀ r 3 c (by omega) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w439130.w181769.w803629,
    h,
    hloc,
    w562577,
    w439130.w181769.w073250 (n := n) hA h₀ 4 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w592151 n h₀,
    w439130.w181769.w329168 n h₀,
    w439130.w181769.w687751 1 C' (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w825825 (a₁ + a' + 2) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w639933 3 (a' + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s hs h hloc w562577 hcop hper small w513829 one w109547 𝒮
  clear w191378 w297025 w382823 w104022 w052863
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yo, shadow⟩ := w788320 shadow
  have hl := hs.w885716
  obtain ⟨l', ne⟩ := w774018 (s.v115716 n C₀ (ex n (j + 1) + 1)) (v558972 (s.v115716 n C₀ (ex n j + 1)) l)
  obtain ⟨B, rfl, -⟩ := w060629 (s.w361384 n C₀ _) (s.w361384 n C₀ _) ne
  have hXY := B.w405995 (s.w361384 n C₀ _) (s.w361384 n C₀ _)
  obtain ⟨hX, hY, ind⟩ := w250976.1 hXY
  have hW : w369767 (v156606 B.X (w136914 B.Y)) :=
    w515275 hX (ind.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (x.val : ℤ)) e)
  obtain ⟨w, hw, w250497⟩ := w562577 𝒮 B.Y _ y (fun p => yo p B.X) hY.1 hW (small _ (w222813 n j)) hy
  have w073250 := hcop 𝒮 w _ _ (fun p => w831599 B.Y ((w439130.w181769.w687699 s) r • yo p B.X ⊞₂ s.w900349 • w851296 (𝒮 p).W (v156606 B.X (w136914 B.Y)))) hw le_rfl
    (by linarith [hs.w643295])
  refine ⟨B.w369714, w, hw, ((shadow.v873474 w250497).v873474 w073250).mono ?_ ?_⟩
  · linarith [hs.w086418 a', hs.w841343 (show a' + 1 ≤ a₁ + a' + 2 + r by omega), hs.w317451 (a' + 1),
      hs.w685472 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨sh, w443008, w305471⟩, hp₁⟩, hp₂⟩
  have weight : (w439130.w181769.v594492 s) ^ r * dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo p B.X)) ≤ (w439130.w181769.w485201 s) (a₁ + a' + 2) * s.lam := by
    rw [← hs.w318629 r, mul_assoc]
    exact mul_le_mul_of_nonneg_left w305471 (pow_pos hs.w162176 r).le
  have w590002 := mul_le_mul_of_nonneg_right (hs.w841343 (show a₁ + a' + 2 ≤ a₁ + a' + 2 + r by omega)) hl.le
  have w928210 := mul_le_mul_of_nonneg_right (hs.w644248 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have w090949 := mul_le_mul_of_nonneg_right (hs.w644248 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have w962775 := mul_le_mul_of_nonneg_right (hs.w086418 a') hl.le
  obtain ⟨yh, mid, hyh⟩ := hloc p (𝒮 p).W (𝒮 p).T j hj (yo p) B.X B.Y (sh.mono (by linarith))
    ((hper p (𝒮 p).W (𝒮 p).T j hj _ _ sh w443008).mono (by linarith)) hXY (by linarith [hs.w827727 4])
  refine ⟨yh, mid.mono (by linarith), fun E hE => (dist_triangle _ _ _).trans (le_trans (add_le_add hp₁ ?_)
    (show _ + (w439130.w181769.w485201 s) (a' + 1) * s.lam ≤ _ by linarith))⟩
  rw [w379801.w739804]
  exact hyh E hE
theorem _root_.w439130.w181769.v715385 {j : ℕ} (hj : j < n) (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : 5 * a' + 17 ≤ w439130.w181769.v080436.al) :
    ∃ a : ℕ, a = 5 * a' + 16 ∧ (∀ c : ℕ, c + 17 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 380 ∧ (w439130.w181769.v599322 d n C₀ j a c → w439130.w181769.w647204 d n C₀ j a c → w439130.w181769.v817492 d n C₀ j a' C')) := by
  obtain ⟨a₁, w382823, hloc⟩ := w439130.w181769.w785427 n h₀ (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨a₁ + a' + 2, by omega, fun c w297025 => ?_⟩
  obtain ⟨C₁, w104022, w046396⟩ := w439130.w181769.w508889 hA h₀ 4 (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w052863, hQ⟩ := w439130.w181769.w972466 (n := n) hA h₀ 5 (c + C₁ + 2) (by omega) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C₂, by omega, fun h h' => ?_⟩
  filter_upwards [w439130.w181769.w803629,
    h,
    h',
    hloc,
    w046396,
    hQ,
    w439130.w181769.w329168 n h₀,
    w439130.w181769.w023869 n h₀,
    w439130.w181769.w348425 n h₀,
    w439130.w181769.w026092 n (C₀ := C₀) (by omega),
    w439130.w181769.w687751 1 (c + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w825825 (a₁ + a' + 2) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w639933 1 (a' + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))]
    with s hs h h' hloc w046396 hQ small w104601 hat base w513829 one w109547 𝒮
  clear w191378 w297025 w382823 w104022 w052863
  set δ := (w439130.w181769.w485201 s) (a₁ + a' + 2) * s.lam
  obtain ⟨l, y, hy, shadow⟩ := h 𝒮
  obtain ⟨yh, shadow⟩ := w788320 shadow
  have hl := hs.w885716
  have hq := s.w361384 n C₀ (ex n (j + 1) + 1)
  obtain ⟨l', ne⟩ := w774018 (s.v115716 n C₀ 1) (v558972 (s.v115716 n C₀ (ex n (j + 1) + 1)) l)
  obtain ⟨B, rfl, -⟩ := w060629 hq (s.w361384 n C₀ _) ne
  obtain ⟨G, hG, lift⟩ := h' 𝒮 (w136914 B.Y) (w104601 1 B.w369714 le_rfl)
    fun ω => (w564940 _ ω).trans (by exact_mod_cast w622667 base (w503898 n j))
  have w726199 := hG.smul hA s.w900349
  rw [hs.w900349, ← pow_succ'] at w726199
  have range : 4 * (s.lam * ((w439130.w181769.v594492 s) + 1)) ≤ s.lam ^ 4 := by
    have : s.lam * ((w439130.w181769.v594492 s) + 1) ≤ s.lam * (w439130.w181769.v594492 s) ^ 2 := by gcongr; linarith [hs.w772309, hs.t]
    linarith [hs.w941266, hs.v049081 (show 2 ≤ 4 by omega), hs.v523752 2]
  have hc := hs.v049081 (show c ≤ c + 1 by omega)
  obtain ⟨z, hz, -, w022743⟩ := w046396 y _ _ _ _ _ hy w726199 le_rfl (by linarith [hs.v523752 4])
    (by linarith [hs.w603497]) (by linarith [hs.w603497])
  have height : s.lam ^ c + s.lam ^ (c + 1) + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 2) := by
    linarith [hs.w165315 (show c + 1 < c + C₁ + 2 by omega), hs.w165315 (show C₁ < c + C₁ + 2 by omega),
      hs.v523752 (c + C₁ + 2)]
  have w675274 : ∀ p, ∃ w226452 : (𝒮 p).W.M.F, v050344 (v908891 B.X B.Y) w226452 ∧ (w698470 (𝒮 p).T j δ (yh p) →
      (∀ E₁ E₂, w648824 s E₁ (w136914 B.X) → w648824 s E₂ (w136914 B.Y) →
        dist w226452 (yh p E₁ ⊞₂ s.w900349 • (𝒮 p).T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ (w439130.w181769.w485201 s) a₁ * s.lam → w225675 (w962033 (w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B w226452)) ≤ (w439130.w181769.w485201 s) a₁ * s.lam →
        w225675 (w962033 (w831599 B.w864864 (w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B w226452))) ≤ (w439130.w181769.w485201 s) a₁ * s.lam → ∀ E, w648824 s E (w136914 B.w864864) →
        dist (w831599 B.w864864 (w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B w226452)) ((𝒮 p).T.q j E) ≤ (w439130.w181769.w485201 s) (a' + 1) * s.lam)) := fun p => by
    by_cases mid : w698470 (𝒮 p).T j δ (yh p)
    · exact (hloc p (𝒮 p).W (𝒮 p).T j hj B δ _ mid).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, w918122 _, fun h => absurd h mid⟩
  choose w226452 fix w884877 using w675274
  obtain ⟨w, hw, -, -, w250497⟩ := hQ 𝒮 B z _ w226452 hq (s.w361384 n C₀ _) (small _ (w222813 n _)) (small _ (by omega))
    (hz.mono le_rfl height)
    (by linarith [hs.w165315 (show 4 < 5 by omega), hs.v523752 4]) fix
  refine ⟨B.w688841, w, hw, w953472.mono (((shadow.v873474 lift).v873474 w022743).v873474 w250497) ?_ ?_⟩
  · linarith [hs.w086418 a', hs.w841343 (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.w317451 (a' + 1),
      hs.w685472 (show 1 ≤ 4 by omega)]
  rintro p ⟨⟨⟨⟨mid, w305471⟩, lift⟩, hp₁⟩, hp₂, hp₃, hp₄⟩ E hE
  obtain ⟨close, last⟩ := w884877 p mid
  obtain ⟨E₁, w371426⟩ := hat _ B.w688841 (Nat.le_add_left 1 _) p
  obtain ⟨E₂, w463963⟩ := hat 1 B.w369714 le_rfl p
  have hz₀ : dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) ≤ 8 * δ := by
    have h₁ := close E₁ E₂ w371426 w463963
    rw [← (𝒮 p).w739804, w379801.w046540, w379801.w460046, dist_comm] at h₁
    have h₂ := w933315 (A.w420401 p.1 y) (A.w420401 p.1 (s.w900349 • G)) ((𝒮 p).v133105 (yh p E₁))
      (s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E₂))
    rw [v746865.w817772, w903466.v039638, hs.w900349, ← v746865.w817772] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (lift E₂ w463963) hl.le
    linarith [w305471 E₁ w371426, hs.w827727 4, dist_triangle4 (A.w420401 p.1 z) (A.w420401 p.1 y ⊞₂ A.w420401 p.1 (s.w900349 • G))
      ((𝒮 p).v133105 (yh p E₁) ⊞₂ s.w900349 • (𝒮 p).v133105 ((𝒮 p).T.G j E₂)) ((𝒮 p).v133105 (w226452 p))]
  have w928210 := mul_le_mul_of_nonneg_right (hs.w644248 (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have w090949 := mul_le_mul_of_nonneg_right (hs.w644248 (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have w962775 := mul_le_mul_of_nonneg_right (hs.w086418 a') hl.le
  have := last (by linarith) (by linarith) (by linarith) _ (hE.w205776 (w138557 (w256805 hq _).1) (B.g 6))
  rw [← ((𝒮 p).T.w146884 j hj).eqv _ _ hE.1, ← (𝒮 p).w739804, w379801.w787094] at this
  rw [← dist_smul (B.g 6)]
  exact (dist_triangle _ _ _).trans ((add_le_add hp₂ this).trans (by linarith))
theorem _root_.w439130.w181769.w803773 {j : ℕ} (hj : j < n) (a' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : 2 * a' + 5 ≤ w439130.w181769.v080436.al) :
    ∃ a : ℕ, a = 3 * a' + 5 ∧ (∀ c : ℕ, c + 32 ≤ w439130.w181769.v080436.be → ∃ C' : ℕ, C' = c + 258 ∧ (w439130.w181769.v817492 d n C₀ j a c → w439130.w181769.w647204 d n C₀ (j + 1) a' C')) := by
  obtain ⟨r, w382823, hloc⟩ := w439130.w181769.w403081 n h₀ (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨a' + 1 + r, by omega, fun c w297025 => ?_⟩
  obtain ⟨C', w104022, w562577⟩ := w439130.w181769.w819135 (n := n) hA h₀ r 5 c (by omega) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega)) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w439130.w181769.w803629,
    h,
    hloc,
    w562577,
    w439130.w181769.w769984 (n := n) hA h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w329168 n h₀,
    w439130.w181769.w003574 n,
    w439130.w181769.w825825 (a' + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w639933 2 (a' + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega))] with s hs h hloc w562577 w409173 small hG one w109547 𝒮 V w104601 hV
  clear w191378 w297025 w382823 w104022
  obtain ⟨l, y, hy, lift⟩ := h 𝒮
  have hl := hs.w885716
  have hq := s.w361384 n C₀ (ex n (j + 1) + 1)
  obtain ⟨I, hI⟩ := w104601.1
  obtain ⟨g, l', w215328, move⟩ := w025352 (s.v115716 n C₀ (ex n (j + 1) + 1)) l I
  have lift' := lift.g (fun p => ((𝒮 p).T.w146884 j hj).eqv) (w138557 (w256805 hq l).1) g
  rw [show w205776 g (w136914 (v724479 _ l)) = w136914 (v724479 _ l') from congrArg w136914 move] at lift'
  have hX := w256805 hq l'
  have ind := w188743 (w542097 _ l') hI (Finset.disjoint_singleton_left.2 w215328)
  choose E₀ w636585 last using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj _ V hX ind w104601 hV
  obtain ⟨w, hw, w250497⟩ := w562577 𝒮 V _ _ (fun p => (𝒮 p).T.q j (E₀ p)) w104601.1 (w515275 hX ind) (small _ (w222813 n _))
    (hy.g hA g)
  have w160814 : s.w900349 ≠ 0 := fun e => hl.ne' (by rw [← hs.w900349, e, NNReal.coe_zero])
  have w135209 : w439130.w181769.w076961 𝒮 (2 * (w439130.w181769.w485201 s) (a' + 1)) (5 * (w439130.w181769.w485201 s) (a' + 1)) (s.w900349⁻¹ • w) (fun p => (𝒮 p).T.G (j + 1)) V := by
    refine w953472.mono (w953472.v873474 lift' w250497) (by linarith [hs.w841343 (show a' + 1 ≤ a' + 1 + r by omega)]) ?_
    rintro p ⟨hp₁, hp₂⟩ E hE
    have weight : (w439130.w181769.v594492 s) ^ r * dist (A.w420401 p.1 (g • y)) ((𝒮 p).v133105 ((𝒮 p).T.q j (E₀ p))) ≤ (w439130.w181769.w485201 s) (a' + 1) * s.lam := by
      rw [← hs.w318629 r, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hp₁ _ (w636585 p)) (pow_pos hs.w162176 r).le
    have h₁ := last p E hE
    rw [← (𝒮 p).w739804, w379801.w460046] at h₁
    have h₂ := (dist_triangle _ _ _).trans (add_le_add hp₂ h₁)
    have h₃ := w903466.v039638 s.w900349 (A.w420401 p.1 (s.w900349⁻¹ • w)) ((𝒮 p).v133105 ((𝒮 p).T.G (j + 1) E))
    rw [v746865.w817772, smul_smul, mul_inv_cancel₀ w160814, one_smul, hs.w900349, ← v746865.w817772] at h₃
    exact le_of_mul_le_mul_left (h₃.ge.trans (by linarith)) hl
  have w350050 := hs.w952470 a'.succ_pos
  obtain ⟨G, w742477, w073079⟩ := w409173 𝒮 _ _ _ _ _ _ V (fun p E hE => ⟨((𝒮 p).T.w804817 _ hj E hE).2,
    hG (𝒮 p).T _ hj E hE, (((𝒮 p).T.w907751 _ hj).w252960 E hE).v463997⟩) w104601 (by linarith) (by linarith)
    (hw.smul hA s.w900349⁻¹) w135209
  refine ⟨G, w742477.mono le_rfl ?_, w073079.mono ?_ ?_⟩
  · rw [NNReal.coe_inv, hs.w900349]
    exact mul_le_of_le_one_left (pow_pos hl _).le (inv_le_one_of_one_le₀ hs.v207317)
  all_goals linarith [hs.w086418 a', hs.w317451 (a' + 1), hs.w606793 1]
end w357961.w080701.v887503
