module

public import P.M54683

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {Γ Δ Θ : Type}

theorem w810160 {Γ' : Type} {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Γ'} (hA : w704569 A Z) (hB : w704569 B Z) :
    w704569 (v908891 A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem w267797 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Θ}
    (hA : Indep A (v908891 B Z)) (hB : Indep B Z) {a b y d : W.M.F} (w173738 : w521195 a) (fa : v050344 A a) (nb : w521195 b)
    (fb : v050344 B b) (w971534 : v050344 Z y) (fd : v050344 Z d) : (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have w551588 : v050344 (v908891 B Z) b := fb.mono w918754
  have w197121 : v050344 (v908891 B Z) y := w971534.mono w240671
  have w501930 : v050344 (v908891 B Z) d := fd.mono w240671
  rw [← (w408906 hA w173738 fa w551588 (w005887 w197121 w501930)).2, ← (w408906 hA w173738 fa w197121 (w005887 w551588 w501930)).2,
    w661912 y (b ⊞₂ d), ← (w408906 hB nb fb fd w971534).2, w661912 d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : v298554 W n lam η}
  {j : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)}

abbrev w389865 (T : v298554 W n lam η) (j : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (v642264 E₁ E₂ s) ⊞₂ w999028 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem w732707 {Z : w131897 → Θ} (h₁ : w369767 E₁) (hi : Indep E₁ (v908891 E₂ Z)) (s : ℤ) :
    w369767 (v642264 E₁ E₂ s) ∧ Indep (v642264 E₁ E₂ s) (v908891 E₂ Z) :=
  hi.w381272 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem w926828 (h : w369767 (v908891 E₁ E₂)) (s : ℤ) : w369767 (v908891 (v642264 E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := w250976.1 h
  obtain ⟨u, i⟩ := w732707 h₁ (hi.mono w656511 (w810160 w656511 w656511)) s
  exact w250976.2 ⟨u, h₂, i.mono w656511 w918754⟩

theorem w853681 (hj : j < n) (h : w369767 (v908891 E₁ E₂)) (s : ℤ) :
    w521195 (w389865 T j E₁ E₂ s) ∧ v050344 (v908891 E₁ E₂) (w389865 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := w250976.1 (w926828 h s)
  have w733864 := (T.w146884 j hj).eqv.v062926 u
  have w605166 := w979112 ((T.w907751 j hj.le).eqv.v062926 h₂) (w999028 η lam)
  refine ⟨(w025576 i ((T.w146884 j hj).w252960 _ u) w733864 w605166).2 (((T.w907751 j hj.le).w252960 _ h₂).smul _),
    w005887 (w733864.mono fun _ _ e => ?_) (w605166.mono w240671)⟩
  simp only [v642264, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F} {X : w131897 → ZMod q} {Z : w131897 → Θ}

abbrev v163401 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem w423917 (hj : j < n) (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
    (w864189 : w704569 E Z) (h₁ : w369767 E₁) (h₂ : w369767 E₂) (i₁ : Indep E₁ (v908891 E₂ (v908891 X Z))) (i₂ : Indep E₂ (v908891 X Z))
    {g : w328301} (g₁ : w205776 g E₁ = fun ω => E₁ ω + v163401 p n (X ω)) (g₂ : w205776 g E₂ = fun ω => E₂ ω + E ω)
    (w180953 : w205776 g (v908891 X Z) = v908891 X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : v780494 (fun ω => v163401 p n (X ω) + s * E ω ≠ v163401 p n (v156606 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (w389865 T j E₁ E₂ s ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ w999028 η lam • T.G j E)))
      (w389865 T j E₁ E₂ s ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ w999028 η lam • T.G j E)) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := w899893 hX hi f
  obtain ⟨hL, iL⟩ := w732707 h₁ i₁ s
  set V := v156606 X fun ω => f (Z ω)
  have w249025 : w704569 V (v908891 X Z) := w013756 f
  have w767909 : w704569 E (v908891 X Z) := fun _ _ e => w864189 _ _ (Prod.mk.inj e).2
  have w616812 : Indep (v642264 E₁ E₂ s) V := iL.mono w656511 fun _ _ e => w249025 _ _ (Prod.mk.inj e).2
  have q := T.w146884 j hj
  have G := T.w907751 j hj.le
  have w971534 : v050344 (v908891 X Z) (yo V) := (h.eqv.v062926 hV).mono w249025
  have fd : v050344 (v908891 X Z) (w999028 η lam • T.G j E) := w979112 ((G.eqv.v062926 hE).mono w767909) _
  have flat := (T.w375785 j hj.le).smul (w999028 η lam) E₂ E (w250976.2 ⟨h₂, hE, i₂.mono w656511 w767909⟩)
  rw [w267797 iL i₂ (q.w252960 _ hL) (q.eqv.v062926 hL) ((G.w252960 _ h₂).smul _) (w979112 (G.eqv.v062926 h₂) _) w971534 fd,
    w497732, w497732, w497732, w971534 g w180953, fd g w180953, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (w933315 _ _ _ _).trans ?_
  have shift := h.w807418 V hV _ hL w616812
  have hL' : w369767 fun ω => v642264 E₁ E₂ s ω + v163401 p n (V ω) := (w616812.w381272 hL fun c => Equiv.addRight (v163401 p n c)).1
  have w305471 := mod _ _ (hL.w205776 g) hL' (le_of_eq_of_le (congrArg v780494 (funext fun ω => ?_)) wrap)
  · have w881442 := w933315 (T.q j (w205776 g (v642264 E₁ E₂ s))) (yo V) (T.q j fun ω => v642264 E₁ E₂ s ω + v163401 p n (V ω)) (yo V)
    rw [dist_self] at w881442 ⊢
    linarith [dist_triangle (T.q j (w205776 g (v642264 E₁ E₂ s)) ⊞₂ yo V)
      ((T.q j fun ω => v642264 E₁ E₂ s ω + v163401 p n (V ω)) ⊞₂ yo V) (T.q j (v642264 E₁ E₂ s) ⊞₂ yo V)]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + v163401 p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : w205776 g (v642264 E₁ E₂ s) ω = v642264 E₁ E₂ s ω + (v163401 p n (X ω) + s * E ω) := by
      simp only [v642264, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
theorem w920775 (hj : j < n) (h₁ : w369767 E₁) (h₂ : w369767 E₂) (i₁ : Indep E₁ (v908891 E₂ (v908891 X Z)))
    (i₂ : Indep E₂ (v908891 X Z)) {g : w328301} (g₁ : w205776 g E₁ = fun ω => E₁ ω + v163401 p n (X ω)) (w315688 : w205776 g X = X)
    {u : W.M.F} (hu : v050344 (v908891 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + v163401 p n (X ω)) ⊞₂ w831599 X u) (T.q j E₁ ⊞₂ w831599 X u) ≤
      dist (g • (w389865 T j E₁ E₂ 0 ⊞₂ u)) (w389865 T j E₁ E₂ 0 ⊞₂ u) := by
  have q := T.w146884 j hj
  have G := T.w907751 j hj.le
  have w605166 : v050344 E₂ (w999028 η lam • T.G j E₂) := w979112 (G.eqv.v062926 h₂) _
  have zero : v642264 E₁ E₂ 0 = E₁ := funext fun ω => by simp [v642264]
  have w163629 : w205776 g (v908891 E₁ X) = v908891 (fun ω => E₁ ω + v163401 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun w315688 ω)
  have proj := w555288 (g := g) (Z := v908891 E₁ X) (w163629 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (w163629 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (w389865 T j E₁ E₂ 0 ⊞₂ u)
  refine le_of_eq_of_le ?_ proj
  rw [w389865, zero, ← (w408906 i₁ (q.w252960 _ h₁) (q.eqv.v062926 h₁) (w605166.mono w918754) (hu.mono w240671)).2,
    w164964 i₁ i₂ w918754 (q.w252960 _ h₁) (q.eqv.v062926 h₁) ((G.w252960 _ h₂).smul _) w605166 hu, w497732, q.eqv g _ h₁, g₁,
    w348128 X u g w315688]

theorem w150890 (hj : j < n) (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : w369767 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : w326873 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : v050344 (v908891 X Z) u)
    (hs : v149832 L ν ϑ R τ D (v908891 X Z) (fun i => yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (w999028 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, w369767 (v908891 E₁ E₂) → dist (w389865 T j E₁ E₂ s) ((w389865 T j E₁ E₂ s).v311397 a) ≤ τ)
    (w482450 : ∀ E₁ E₂, w369767 (v908891 E₁ E₂) → ∃ χ : w560912 L.S, w032032 χ R ∧ L.w991640 χ ≠ ∞ ∧ ϑ * (L.w991640 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.w649606 (s : AlgebraicClosure (ZMod p)) χ) (w389865 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, v780494 (fun ω => v163401 p n (X ω) + c i * ε (Z ω) ≠ v163401 p n (v156606 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : w131897 → ZMod q) (hX' : w369767 X') :
    w074979 (δ + κ + 4 * τ + D) (T.q j) X' (v163401 p n) (w963006 X (w831599 X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := w264918 (ZMod (p ^ n)) (hX.1.v908891 hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := w264918 (ZMod (p ^ n)) (h₂.1.v908891 i₂.2.1)
  have h₁₂ : w369767 (v908891 E₁ E₂) := w250976.2 ⟨h₁, h₂, i₁.mono w656511 w918754⟩
  have i₁₂ := (i₁.v084743 i₂).1
  obtain ⟨g, w269027, w180953⟩ := w707265 h₁₂ i₁₂ fun z => Equiv.addRight (v163401 p n z.1, ε z.2)
  have g₁ : w205776 g E₁ = fun ω => E₁ ω + v163401 p n (X ω) := congrArg (Prod.fst ∘ ·) w269027
  have g₂ : w205776 g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) w269027
  obtain ⟨χ, range, fin, dg, w305471⟩ := w482450 E₁ E₂ h₁₂
  have w043798 := hs (v908891 E₁ E₂) (fun i => w389865 T j E₁ E₂ (c i)) (fun i => (w389865 T j E₁ E₂ (c i)).v311397 a)
    (w389865 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(w853681 hj h₁₂ _).1, (w853681 hj h₁₂ _).2,
      (w199992 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (w853681 hj h₁₂ 0).1
    (w853681 hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ w305471 (c i)) (by simpa using w305471 0) fun i => by
      set v := yo (v156606 X fun ω => f i (Z ω))
      have inner := w933315 v y v (w999028 η lam • T.G j fun ω => ε (Z ω))
      have w542889 := w933315 ((w389865 T j E₁ E₂ (c i)).v311397 a) (v ⊞₂ y) (w389865 T j E₁ E₂ (c i))
        (v ⊞₂ w999028 η lam • T.G j fun ω => ε (Z ω))
      rw [dist_self] at inner
      rw [dist_comm (w560912.v311397 _ _)] at w542889
      linarith [w472600 g ((w389865 T j E₁ E₂ (c i)).v311397 a ⊞₂ (v ⊞₂ y))
        (w389865 T j E₁ E₂ (c i) ⊞₂ (v ⊞₂ w999028 η lam • T.G j fun ω => ε (Z ω))), clip E₁ E₂ (c i) h₁₂,
        w423917 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ w180953 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := w621449 hX (w348128 X u)
  refine w400172 (T.w146884 j hj).eqv eqv (E := E₁) (X := X) (w250976.2 ⟨h₁, hX, i₁.mono w656511
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (w920775 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) w180953) hu).trans w043798

end w357961.w080701.w565168
