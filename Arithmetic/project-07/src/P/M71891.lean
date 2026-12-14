module
public import P.M13863
public import P.M88908
public import P.M50171
public import P.M95535
public import P.M78082
public import P.M72616

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.w439130.w181769.w603088 {s : Sc} {𝒮 : w439130.w181769.w889322 A n C₀ s} {x} {z ε ε' D D' : ℝ} (h : w439130.w181769.w978549 d 𝒮 x z ε D) (hε : ε ≤ ε')
    (hD : D ≤ D') : w439130.w181769.w978549 d 𝒮 x z ε' D' := fun L hL =>
  let ⟨y, hy, hl⟩ := h L hL
  ⟨y, hy.mono le_rfl hD, hl.mono hε hε⟩
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.v412612
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) x (y : A.M.F) (L : w131897 → ℤ) (z ς e ε D : ℝ),
    (∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) → s.w637976 n C₀ ≤ z → v322820 s.J z L → IsRat d y ((w439130.w181769.v594492 s) + 1) D →
    w439130.w181769.w076961 𝒮 ς e y x L → ς ≤ ε → e + s.w109547 1 ≤ ε → w439130.w181769.w978549 d 𝒮 x z ε D := by
  filter_upwards [w439130.w181769.w802824 (A := A) (n := n) h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w904956 n (C₀ := C₀) (by omega)]
    with s w305471 w104601 𝒮 x y L z ς e ε D hx hz hL hy hl w772462 he L' hL'
  obtain ⟨g, hg⟩ := hL.conj hL'
  exact ⟨g • y, hy.g hA g,
    (w305471 𝒮 ς e _ x _ L' hx (w104601 z L' hz hL') hg (hl.g (fun p => (hx p).1) hL.v807956 g)).mono w772462 he⟩
theorem _root_.w439130.w181769.w949448 (C₁ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w297025 : 30 * C₁ + 79 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 30 * C₁ + 77 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j : ℕ) (α z ς e ε D : ℝ) (L : w131897 → ℤ)
    (w : A.M.F) (u : ∀ p, (𝒮 p).W.M.F), j < n → α ∈ Set.Icc (0 : ℝ) 1 → s.w637976 n C₀ ≤ z → v322820 s.J z L →
    IsRat d w (s.lam ^ C₁) D → D ≤ 2 * s.J ^ 2 → (w953472 ς fun p => dist (A.w420401 p.1 w) ((𝒮 p).v133105 (u p)) ≤ e) →
    (∀ p E, w648824 s E L → dist (w831599 L (u p)) ((𝒮 p).T.w950745 j α E) ≤ s.w109547 1) →
    ς + s.w109547 1 ≤ ε → e + 4 * s.w109547 1 ≤ ε → ε ≤ 1 / 2 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) z ε (D + s.lam ^ C')) := by
  obtain ⟨C', w382823, w424751⟩ := w439130.w181769.w625418 (n := n) hA h₀ (C₁ + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [w424751,
    w439130.w181769.w769984 (n := n) hA h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.v412612 (n := n) hA h₀,
    w439130.w181769.w904956 n (C₀ := C₀) (by omega),
    w439130.w181769.w705811,
    w439130.w181769.w889128,
    w439130.w181769.w739528 n 0 1 (w439130.w181769.w293353 (n : ℝ)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num))]
    with s w424751 w409173 w592256 w104601 ⟨_, w485201, pos, anti⟩ hw hn hl 𝒮 j α z ς e ε D L w u hj hα hz hL w775088 hD w305471 hu w772462 he hε
  clear w297025 w382823
  have w109547 : s.w109547 (C₁ + 1) ≤ s.w109547 1 := anti (by omega)
  have hw₀ : 0 ≤ v489123 (w439130.w181769.v066965 s) := by linarith [hw.w622578, hw.pos]
  obtain ⟨w', w584661, -, w418967⟩ := w424751 𝒮 L w _ D u hL.v807956 w775088 (pow_le_pow_right₀ hl (by omega)) hD
  have lift : w439130.w181769.w076961 𝒮 (ς + s.w109547 1) (e + 2 * s.w109547 1) w' (fun p => (𝒮 p).T.w950745 j α) L :=
    (w305471.v873474 w418967).mono (by linarith) fun p ⟨h₁, h₂⟩ E hE => by
      have h₃ := hu p E hE
      rw [← (𝒮 p).w739804] at h₃
      linarith [dist_triangle (A.w420401 p.1 w') ((𝒮 p).v133105 (w831599 L (u p))) ((𝒮 p).v133105 ((𝒮 p).T.w950745 j α E))]
  have unit : √(n * v489123 (w439130.w181769.v066965 s)) ≤ 1 := by
    have h₁ : (w439130.w181769.w485201 s) 1 ≤ 1 := by simpa [w439130.w181769.w485201] using w485201 (Nat.zero_le 1)
    have h₂ : n * v489123 (w439130.w181769.v066965 s) ≤ n * (w439130.w181769.w485201 s) 2 := by gcongr; exact hw.w433810
    rw [pow_zero, mul_one] at hn
    exact Real.sqrt_le_one.2 (by linarith)
  obtain ⟨y, hy, hlift⟩ := w409173 𝒮 _ _ _ _ w' _ L (fun p E hE => ⟨((𝒮 p).T.w793428 j hj α hα E hE).1,
    (w070728 _ hj hα hw₀ hE).trans unit, ((w678998 _ hj hα).w252960 E hE).v463997⟩) (w104601 z L hz hL) (by linarith)
    (by linarith [pos 1]) w584661 lift
  exact w592256 𝒮 _ y L z _ _ ε _ (fun p => ⟨(w678998 _ hj hα).eqv, w294548 _ hj hα⟩) hz hL hy hlift w772462 (by linarith)
theorem _root_.w439130.w181769.v863677 (C₁ : ℝ) (κ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C₁ : ℝ)] [w439130.w181769.w488775 (C : ℝ)] (w191378 : κ + 6 ≤ w439130.w181769.v080436.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (j k : ℕ), j < n → 5 ≤ k →
    k ≤ 2 * (w439130.w181769.v594492 s) ^ κ → ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.w637976 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j α) (z / 2 + s.w637976 n C₀) ε₁ D₁ →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (w288375 z)) ε₂ D₂ →
    k * (ε₁ + ε₂) ≤ √(v489123 (w439130.w181769.v066965 s)) / (16 * √n * √(w439130.w181769.v594492 s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    w439130.w181769.w978549 d 𝒮 (fun p => (𝒮 p).T.w950745 j (α - 1 / k)) z (ε₁ + ε₂ + 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k + (w439130.w181769.w485201 s) (κ + 5))
      (D₁ + D₂ + (w439130.w181769.v739766 s) * Real.log (w288375 z) + s.lam ^ C')) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c₁, w382823, w423081⟩ := w439130.w181769.w841226 (n := n) hA h₀ C₁ κ (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨c₂, w104022, w035530⟩ := w439130.w181769.w949448 (n := n) hA h₀ 4 (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [w423081,
    w035530,
    w439130.w181769.w272938 n (C₀ := C₀) (by omega),
    w439130.w181769.w426592 n h₀ 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w904956 n (C₀ := C₀) (by omega),
    w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w949222 (n := n) hn κ (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w484879,
    w439130.w181769.w889128,
    w439130.w181769.w607795,
    w439130.w181769.w639933 16 (κ + 5) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w705811,
    w439130.w181769.w861565 2 κ (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 2 c₁ (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 (2 * C₁) 1 (w439130.w181769.w409172 C₁) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555,
    w439130.w181769.w028810 8 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w759494 h₀]
    with s w423081 w035530 w211270 hloc w104601 ⟨hΔ, _⟩ ⟨w319290, _⟩ ⟨_, w221939⟩ hw ⟨_, slope⟩ hti ⟨_, w485201, pos, _⟩ hκ hc₁ hC₁
      ⟨_, w326185, w308795⟩ ht w683593 𝒮 j k hj hk w666504 α z ε₁ ε₂ D₁ D₂ hz hzJ hα hα' h₁ h₂ hε w731726 w027689
  clear w191378 w382823 w104022
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have w513829 : 8 ≤ s.J := ht.trans (w326185.trans w308795)
  obtain ⟨hQ, -, w463900⟩ := w401774 (show 0 ≤ z by linarith)
  have hk₀ : (0 : ℝ) ≤ 1 / k := by positivity
  have hk₁ : (1 : ℝ) / k ≤ 1 / 5 := by gcongr
  have m₁ : α - 1 / k ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m₂ : (1 : ℝ) / k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₀, by linarith⟩
  have w686601 := w355114 (J := s.J) (z := z / 2 + s.w637976 n C₀) (by linarith) (by linarith) 0
  have sY := w355114 (J := s.J) (z := z - Real.log (w288375 z)) (by linarith) (by linarith) 1
  obtain ⟨w041028, hg, w745764⟩ := w211270 z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  choose g hg using fun v : Fin k => hg (v272779 k v) (by
    simpa [v272779] using (Nat.cast_le.2 v.2.le).trans (w666504.trans hκ))
  choose E' w745764 using w745764
  choose E₁ E₂ w405995 w305471 hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.w950745 j (α - 1 / k)) ((𝒮 p).T.w950745 j (1 / k)) _ _
    (w288375 z) (E' p) (w678998 _ hj m₁) (w678998 _ hj m₂) (w294548 _ hj m₁) (w294548 _ hj m₂) w686601.v807956 sY.v807956
    (w104601 z _ (by linarith) w041028) (w745764 p).1 (w745764 p).2.1 (w745764 p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ w686601
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  obtain ⟨w, w775088, w418967⟩ := w423081 𝒮 j k (w288375 z) α ε₁ ε₂ D₁ D₂ ⟨_, _, w686601.v807956, sY.v807956, y₁, y₂, r₁, r₂, l₁, l₂, g, E₁, E₂,
    w405995, fun p v => w389734 (by linarith) (w405995 p) (w305471 p) (hg v)⟩ hj hk w666504 hQ (by linarith) hα hα' hε w731726 w027689
  have hw₁ : 0 ≤ 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k := by have := hw.pos; positivity
  refine w439130.w181769.w603088 (w035530 𝒮 j _ z _ _ _ _ _ w _ hj m₁ (by linarith) w041028 w775088 ?_ w418967 hu (by linarith [pos 1])
    (by linarith) ?_) le_rfl (by linarith [v106699 (show 2 ≤ s.lam by linarith) c₁ c₂])
  · have h₃ : (w439130.w181769.v739766 s) * Real.log (w288375 z) ≤ s.lam * (C₁ * s.J) :=
      mul_le_mul slope (by linarith) (Real.log_natCast_nonneg _) (by linarith)
    have h₄ : 2 * C₁ * s.lam ^ 1 * s.J ≤ s.J * s.J := by gcongr
    nlinarith
  · have inv : (w439130.w181769.v594492 s)⁻¹ ≤ 8⁻¹ := by gcongr
    have h₃ : (w439130.w181769.w485201 s) (κ + 5) ≤ (w439130.w181769.v594492 s)⁻¹ := by simpa [w439130.w181769.w485201] using w485201 (show 1 ≤ κ + 5 by omega)
    have h₄ := le_mul_of_one_le_left (add_nonneg          (w147666 l₁ w683593) (w147666 l₂ w683593))
      (show (1 : ℝ) ≤ k by linarith)
    have h₅ : 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k ≤ 2 * (1 / 4) * 8⁻¹ / 1 := by
      gcongr
      exacts [hw.small.le, w221939.trans inv, by linarith]
    linarith
end w357961.w080701.v645675
