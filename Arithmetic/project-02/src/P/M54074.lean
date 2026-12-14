import P.M78562
import P.M11504
import P.M76112

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w560388 w903466 w080701

private def w719260 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} {n : ℕ} {η l : ℝ}
    (T : v501792 D n η l) (h : w080701.w478944 p η l) : v298554 W n l η where
  G := T.G
  q := T.q
  f := T.f
  w006941 E _ := T.w006941 E
  w907751 := T.w907751
  w375785 j hj := T.w515524 j j le_rfl hj
  w279611 j hj E hE := by simpa using T.w200134 j hj (-1) E hE
  w145197 j hj E E' _ _ := T.w145197 j hj E E'
  w515524 := T.w862361
  w804817 j hj E hE := ⟨(T.w308441 j hj E hE).2, w502244.w446288 T (by linarith [h.w868376]) hj hE⟩
  w214300 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  w090835 j hj α hα := by
    simpa only [w502244.w602665 _ _ hα.1] using (T.w214300 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  w793428 _ hj _ hα _ hE := w502244.w793428 T hj h hα hE
  w146884 := T.w146884
  w213170 := T.w213170
  w215372 := T.w215372
  w628497 := T.w628497
  w079639 := T.w310133
  w647571 := T.w647571
  w371964 j hj E₁ E₂ hE := (T.w997410 j hj 1 le_rfl E₁ E₂ hE).2.2.2
  w135095 j hj _ _ _ _ hE hs := w502244.w229237.w669449 (y := w583508.mul (w452652 η l) (T.G j)) (T.w865438 j hj) hE hs
  w968432 _ hj _ hr _ _ hE := w502244.w968432 T hj hE h.w868376 hr
  w196907 j hj ρ hρ E hE := ⟨(T.w838158 j hj ρ hρ).1.w252960 E hE, (T.w838158 j hj ρ hρ).2 E hE⟩
  w557169 j hj ϱ w041845 E E' hE := by
    have line : w080701.v642264 E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [w080701.v642264, Int.cast_natCast]
    exact line ▸ T.w250142 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 w041845) E E' hE
  w903478 _ hj _ _ s _ _ _ hk hc hα hα₁ hE := w502244.w903478 T hj hE hk hc h hα hα₁ s
  w924127 _ hj _ _ s _ _ hk hc hE := w502244.w924127 T hj hE hk hc s



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def w643579 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, w247121 η l

private theorem w685911 : IsOpen (w643579 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem w454359 (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) : w643579 η Λ ⊆ v383305 p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem w429251 (h : w695525.w733118 p η Λ) (w713276 : Λ.Nonempty) : 0 < w262536 η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) w713276
  obtain ⟨-, w512593, w173977, w079641, -⟩ := h.par l hl
  have w970058 : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have w375500 : lo η l < v579514 η l := by rw [lo, v579514]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem w046730 (h : w695525.w733118 p η Λ) (w713276 : Λ.Nonempty) (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) : v364617 p (w868153 (w643579 η Λ)) lam where
  pf := w018765 w685911.measurableSet (w454359 hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, w355081, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l w355081))
  pos := (w311936 h hl).1 ▸ w429251 h w713276

omit [NeZero p] in
private theorem w360112 (h : w695525.w733118 p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, v579514 η l ≤ lam) :
    w025060 p (w868153 (w643579 η Λ)) (w868153 (w643579 η Λ)) = w262536 η Λ ∧ w254600 p (w868153 (w643579 η Λ)) = w207313 η Λ :=
  ⟨(w311936 h hl).1, (w311936 h hl).2.1⟩

open Classical in
private theorem w249650 [W.IsDense] {D : v873289 W} (S : w911996 D) (h : w695525.w733118 p η Λ)
    (L : ∀ l : Λ, w057328 D η l) (𝒥 : w090445 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, w369767 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, w247121 η l ⊆ v383305 p) {lam : ℝ≥0} (ok : v364617 p (w868153 (w643579 η Λ)) lam) (hl : ∀ l ∈ Λ, v579514 η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : w369767 (fun ω α => E α ω)) :
    dist (S.v248192 (w868153 (w643579 η Λ)) n E a) (w075803.w158275 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * v489123 η)) := by
  obtain ⟨-, -, w305471⟩ := w311936 h hl
  have link : ∀ (l : Λ) (j : Fin n) E, w369767 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (w609296 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (w551233.w185481 j.2 hE)).symm
  have steps : w727035 p (∑ l ∈ Λ, (lo η l).toNNReal • w609296 η l) := w727035.v078602 fun l hl => (w516697 (hI l hl)).smul _
  rw [S.w280015 hI 𝒥 link hE a]
  exact (S.w343521 ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left w305471 (by positivity))

end Windows

open Classical in
theorem w870486 : w697938 := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := w483252 (w682168 p) W
  obtain ⟨D⟩ := w480219 (W := c.W')
  obtain ⟨S⟩ := w187355 D hp
  have h : ∀ l ∈ Λ, w080701.w478944 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, w057328 D η l := fun l => (w481693 (h l l.2)).some
  choose T hT using fun l : Λ => w303233 (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := w362210 h hd T hp ⟨h0, h4⟩
  obtain ⟨w864376, hK', e'⟩ := c.w140537 𝒥 hK
  have hw : w695525.w733118 p η Λ := ⟨h, hd⟩
  refine ⟨w864376, ⟨hK', fun w713276 hI lam w605702 => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.w553964 Unit, c.g, c.F, w719260 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.v133105 (e l j E hE))⟩⟩
  have ok := w046730 hw w713276 hI w605702
  obtain ⟨ξ, hξ⟩ := sc p W c D S (w643579 η Λ) lam m w685911 (w454359 hI) ok
  obtain ⟨w927159, w394330⟩ := w360112 hw w605702
  have zeta := S.w870895 (n := m + 1) ok.pf ok.le
  rw [w927159, w394330] at zeta
  rw [w927159] at hξ
  refine ⟨w843581 c (S.v248192 (w868153 (w643579 η Λ)) (m + 1)), ξ, w097463 c zeta, hξ, fun E a hE => ?_⟩
  have w158275 : w075803.w158275 w864376 E a = c.v133105 (w075803.w158275 𝒥 E a) := e' _ _
  rw [w158275]
  exact (congrArg (· ^ 2) (c.w188693.dist_eq _ _)).trans_le
    (w249650 S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok w605702 E a hE)

end w439130.w906888
