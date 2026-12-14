import P.M74285

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

private theorem w628255 {x : w583508 W j} (hx : w762319 x) : w762319 (x.up (j + 1)) :=
  ⟨hx.eqv.comp (w884073 (Nat.le_succ j)), fun _ hE =>
      hx.w252960 _ (hE.comp (w884073 (Nat.le_succ j)))⟩

private theorem w984390 (x : w583508 W j) : w419586 x = pre 1 x := funext fun L => by simp [w419586, pre]

private theorem w559243 (x : w583508 W j) : (w419586 x).up (j + 1 + 1) = w419586 (x.up (j + 1)) :=
  funext fun L => by
  have low : w117678 p 0 ∘ v040221 p (j + 1) ∘ L = w117678 p 0 ∘ L :=
      funext fun ω => w480008 (by omega) (by omega) _
  have high : w467582 p j ∘ v040221 p (j + 1) ∘ L = v040221 p j ∘ w467582 p (j + 1) ∘ L :=
    funext fun ω => (w368836.w612643 (Nat.le_succ j) _).symm
  simp only [w583508.up, w419586, low, high]

theorem w657601 (w569152 : w566130) (w135702 : w561869) :
    w514330 := by
  intro p _ _ W _ j l θ R t x q x' hp hsum h
  obtain ⟨⟨w733626, w871309, w770535⟩, ⟨lx, w056214, lq⟩, split⟩ := h
  have one : ∀ {k} {y : w583508 W k}, Le y (w851296 W) → Le y fun E => (1 : ℝ≥0) • w851296 W E := fun hy => by
    simpa using hy
  have w148394 := w135702 w733626 (one lx)
  have w697094 := w135702 w871309 (one w056214)
  have w751525 := w135702 w770535 lq
  have nu := w628255 w871309
  refine ⟨⟨w984390 x ▸ w148394.1, w984390 x' ▸ w697094.1, w751525.1⟩, ⟨?_, ?_, w751525.2.1⟩, ?_⟩
  · rw [w984390]
    simpa using w148394.2.1
  · rw [w984390]
    simpa using w697094.2.1
  intro Δ A₁ A₂ Z c hA hi hc
  have all : w369767 (v908891 (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂))
      (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂))) :=
    (w368836.w879404 hA ((w660867 (j + 1)).prodMap
        (w660867 (j + 1)))).comp
      (w546029 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨hN, hB, hNB⟩ := w250976.1 all
  have w761243 : Indep (v908891 (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂))
      (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂))) Z :=
    hi.mono (w368836.w733382 (fun a : ZMod (p ^ (j + 1 + 1)) × ZMod (p ^ (j + 1 + 1)) =>
      ((w117678 p 0 a.1, w117678 p 0 a.2), (w467582 p (j + 1) a.1, w467582 p (j + 1) a.2)))
          (v908891 A₁ A₂)) fun _ _ e => e
  have w449987 := w426155 hNB w761243
  have w182151 := w181844.w838602 w761243 (w181844.w240671 _ _)
  have w690815 : w704569 (w467582 p (j + 1) ∘ A₁) (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.fst (congrArg Prod.fst e)
  have w998671 : w704569 (w467582 p (j + 1) ∘ A₂) (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) :=
    fun _ _ e => congrArg Prod.snd (congrArg Prod.fst e)
  have w657079 : ∀ (y : w583508 W (j + 1)), w762319 y → ∀ s : ℤ,
      v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z)
              (y (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) s)) :=
    fun y hy s => (hy.eqv.v062926 (w250976.1 (w926828 hB s)).1).mono (w373903 w690815 w998671 s)
  have w670251 := (nu.eqv.v062926 (w250976.1 hB).2.1).mono w998671
  have w986581 : ∀ v, v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z) (c v) :=
    fun v => (hc v).mono (w181844.w240671 _ _)
  have w028713 : ∀ v : Fin 3, v050344 (v908891 (v908891 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂)) Z)
      ((l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1)
          (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v) :=
    fun v => w005887 (w005887 (w979112 (w657079 x w733626 _) l) (w979112 w670251 l)) (w986581 v)
  have label : ∀ v : Fin 3, (l • w419586 x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (w419586 x').up (j + 1 + 1) A₂) ⊞₂ c v =
      l • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂
        ((l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1)
            (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v) := by
    intro v
    rw [w559243, w984390, w984390, ← w658576, w569152 w733626 (one lx) nu A₁ A₂ hA,
        one_smul, w658576, w658576]
    exact (w408906 w449987 ((w386961 hN.1).smul l) (w979112 (w866599 hN.1) l)
      (w005887 (w979112 (w657079 x w733626 _) l) (w979112 w670251 l)) (w986581 v)).2.symm
  have w873784 : (w136360 θ fun v => (l • w419586 x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • (w419586 x').up (j + 1 + 1) A₂)
      ⊞₂ c v) =
      R • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂ w136360 θ fun v =>
        (l • x (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) (w074350 v)) ⊞₂ l • x'.up (j + 1)
            (w467582 p (j + 1) ∘ A₂)) ⊞₂ c v := by
    have weight : θ ≤ 3 * l := hsum ▸ le_self_add
    have w433116 : 3 * l - θ = R := by rw [← hsum, add_tsub_cancel_left]
    simp only [label]
    rw [w136360, w896687 (w085346 hp) hN w449987 w028713 l 6, Nat.cast_ofNat,
      w051627 hN w449987 (w118409 (w085346 hp) w028713 6) weight, w433116]
  have w926001 : (pre R q (v642264 A₁ A₂ 6) ⊞₂ R • (w419586 x').up (j + 1 + 1) A₂) ⊞₂ w136360 θ c =
      R • w851296 W (v908891 (w117678 p 0 ∘ A₁) (w117678 p 0 ∘ A₂)) ⊞₂
        ((q (v642264 (w467582 p (j + 1) ∘ A₁) (w467582 p (j + 1) ∘ A₂) 6) ⊞₂ R • x'.up (j + 1)
            (w467582 p (j + 1) ∘ A₂)) ⊞₂ w136360 θ c) := by
    have w836529 : R • w419586 (x'.up (j + 1)) A₂ = pre R (fun E => R • x'.up (j + 1) E) A₂ := by
      simp only [w419586, pre, w658576]
    rw [w559243, w836529, w569152 w770535 lq (w352282.w238697 nu R) A₁ A₂ hA 6]
    exact (w408906 w449987 ((w386961 hN.1).smul R) (w979112 (w866599 hN.1) R)
      (w005887 (w657079 q w770535 6) (w979112 w670251 R)) (w604824 hp w449987.2.1 w986581 θ)).2.symm
  rw [w873784, w926001]
  exact (pow_le_pow_left₀ dist_nonneg (w849039.w834225 _ _ _) 2).trans
      (split _ _ Z c hB w182151 hc)

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

private theorem w228671 {α β : Type} [Fintype α] [Fintype β] {V : w131897 → α} (h : w369767 V)
    (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : w369767 fun ω => f (V ω) :=
  w368836.w879404 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem w223338 {Γ Δ : Type} {K : Type} [Field K] {W : w058570 K} [W.IsDense]
    {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y)
    (hy' : v050344 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [w661912 y' (x ⊞₂ y), (w408906 h hN hx hy hy').2]

theorem w524953 : w364306 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', w745764, ind⟩ := w264918 (ZMod (p ^ (j + 1))) hE.1
  have u : w369767 (v908891 E E') := w250976.2 ⟨hE, w745764, ind.symm⟩
  obtain ⟨κ, hκ⟩ := w055889 (p := p) j
  have four : w369767 fun ω => ((w117678 p 0 (E ω), w117678 p 0 (E' ω)), (w467582 p j (E ω), w467582 p j (E' ω))) :=
    (w368836.w879404 u ((w660867 j).prodMap (w660867 j))).comp
      (w546029 (Equiv.prodProdProdComm _ _ _ _))
  let N : w131897 → ZMod p := w117678 p 0 ∘ E
  let N' : w131897 → ZMod p := w117678 p 0 ∘ E'
  let L : w131897 → ZMod (p ^ j) := w467582 p j ∘ E
  let L' : w131897 → ZMod (p ^ j) := w467582 p j ∘ E'
  let S : w131897 → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : w369767 (v908891 N (v908891 N' (v908891 L' S))) :=
      w228671 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : w369767 (v908891 N' (v908891 N (v908891 S L'))) :=
      w228671 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : w369767 (v908891 N (v908891 N' (v908891 L L'))) := w228671 four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨w820613, hA₁, iA⟩ := w250976.1 hA
  obtain ⟨w627000, hA₂, w816853⟩ := w250976.1 hA₁
  obtain ⟨w066745, uS, -⟩ := w250976.1 hA₂
  obtain ⟨-, hB₁, w571457⟩ := w250976.1 hB
  obtain ⟨-, -, iB'⟩ := w250976.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := w250976.1 hC
  obtain ⟨-, w591834, w680921⟩ := w250976.1 hC₁
  obtain ⟨w302988, -, w853003⟩ := w250976.1 (w368836.w082672 u)
  have w499205 : w704569 (v908891 N' fun ω => E ω + E' ω) (v908891 N' (v908891 N S)) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (w660867 j).1 ?_⟩
    simp only [Prod.mk.injEq, w142077, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have w981578 : w704569 (v908891 N' (v908891 N S)) (v908891 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [v908891, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (w117678 p 0) e.2
    have h := congrArg (w467582 p j) e.2
    rw [w142077, w142077, e.1] at d
    have w240417 := add_right_cancel d
    rw [hκ, hκ, e.1, w240417] at h
    exact ⟨e.1, w240417, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (w205776 g E)
    rw [smul_comm, hq.eqv g E hE]
  have w006562 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (w250976 (E := w117678 p 0 ∘ E) (E' := w467582 p j ∘ E)).1
      (w368836.w879404 hE (w660867 j))
    show g • ρ • pre R q E = ρ • pre R q (w205776 g E)
    rw [smul_comm, pre, pre, w497732, smul_comm g R, w700113 g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := w851296 W N'
  set Q := ρ • q L'
  set F' := l • w851296 W fun ω => E ω + E' ω with hF'
  have w173738 : w521195 a := w386961 w627000.1
  have fa : v050344 N' a := w866599 w627000.1
  have nb : w521195 (l • w851296 W N) := (w386961 w820613.1).smul l
  have fb : v050344 N (l • w851296 W N) := (w140289 N).1.smul l _ (w866599 w820613.1)
  have w249014 : v050344 S (l • w851296 W S) := (w140289 S).1.smul l _ (w866599 uS.1)
  have w268104 : v050344 L' Q := (w140289 L').1.smul ρ _ (hq.eqv.v062926 w066745)
  have w824006 : w521195 F' := (w386961 w302988.1).smul l
  have w461042 : v050344 (fun ω => E ω + E' ω) F' := (w140289 _).1.smul l _ (w866599 w302988.1)
  have w774227 : w704569 N' E' := fun _ _ e => congrArg (w117678 p 0) e
  have w233135 : w704569 L' E' := fun _ _ e => congrArg (w467582 p j) e
  have w549333 : ∀ c : ℝ≥0, v050344 N' (c • a) := fun c => (w140289 N').1.smul c _ fa
  have w387513 : v050344 E' (Q ⊞₂ s • a) := (w140289 E').1.box _ (w268104.mono w233135) _ ((w549333 s).mono w774227)
  have key : ρ • pre R q E' ⊞₂ F' = l • w851296 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • w851296 W S)) := by
    have w509628 : Indep N' (v908891 N S) := w571457.mono (w894829.w656511 _) fun _ _ e => by
      simp only [v908891, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • w851296 W N ⊞₂ l • w851296 W S) := by
      rw [hF', ← w658576, ← w658576, ← w658576,
          ← (w878789 (w853003.symm.mono w774227 (w894829.w656511 _))).1,
        w715882 w499205 w981578, (w878789 w509628).1,
            (w878789 (iB'.mono (w894829.w656511 _) (w894829.w918754 _ _))).1]
    have o₁ : w704569 S (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : w704569 N' (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have w165681 : w704569 L' (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have w434325 : v050344 (v908891 N' (v908891 L' S)) (l • w851296 W S ⊞₂ l • a) :=
        (w140289 _).1.box _ (w249014.mono o₁) _ ((w549333 l).mono o₂)
    have w227490 : v050344 (v908891 N' (v908891 L' S)) (Q ⊞₂ s • a) :=
        (w140289 _).1.box _ (w268104.mono w165681) _ ((w549333 s).mono o₂)
    have prod := (w986775 w816853 (w173738.smul l) (w173738.smul s) (by rw [w224828]; exact w173738.smul _)
        (w549333 l) (w549333 s)
      (w249014.mono (w894829.w240671 _ _)) (w268104.mono (w894829.w918754 _ _))).2.2
    rw [pre, w658576, smul_smul, w661912 _ Q, ← hs, ← w539883.w752517,
      w661912 (Q ⊞₂ s • a ⊞₂ l • a) F', w661912 (Q ⊞₂ s • a) (l • a),
      ← w223338 w853003 w824006 w461042 ((w549333 l).mono w774227) w387513, w661912 F' (l • a), split,
      w223338 iA nb fb (w249014.mono o₁) ((w549333 l).mono o₂), w223338 iA nb fb w434325 w227490,
          w661912 (l • w851296 W S) (l • a),
      w661912 Q (s • a), prod, w224828, add_comm l s, w661912 (l • w851296 W S) Q]

  have fU : v050344 (v908891 L L') (Q ⊞₂ l • w851296 W S) :=
      (w140289 _).1.box _ (w268104.mono (w894829.w240671 _ _)) _
    (w249014.mono fun _ _ e => by simp only [v908891, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have w808138 : w704569 E (v908891 N L) := fun _ _ e => (w660867 j).1 e
  have w745565 : w704569 (v908891 N L) E := fun _ _ e => by simp only [v908891, N, L, Function.comp, e]
  calc v551651 W l (fun E => ρ • pre R q E) E = w831599 E (ρ • pre R q E' ⊞₂ F') := w295944 w006562 l u
    _ = w831599 (v908891 N L) (l • w851296 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • w851296 W S))) := by
      rw [key, w542026 w808138 w745565]
    _ = l • w851296 W N ⊞₂ w831599 L (Q ⊞₂ l • w851296 W S) :=
      w164964 iC w680921 (w894829.w918754 _ _) nb fb (w173738.smul _) (w549333 _) fU
    _ = pre l (v551651 W l fun E => ρ • q E) E := by rw [pre, w295944 eqv l w591834]

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

private theorem w246462 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w369767 (w117678 p 0 ∘ L) ∧ w369767 (w467582 p j ∘ L) ∧ Indep (w117678 p 0 ∘ L) (w467582 p j ∘ L) :=
  w250976.1 (w368836.w879404 hL (w660867 j))

private theorem w598445 {j : ℕ} {L : w131897 → ZMod (p ^ (j + 1))} (hL : w369767 L) :
    w851296 W L = w851296 W (w117678 p 0 ∘ L) ⊞₂ w851296 W (w467582 p j ∘ L) := by
  rw [← (w878789 (w246462 hL).2.2).1]
  exact w715882 (fun _ _ e => (w660867 j).1 e) fun _ _ e => by
    simp only [v908891, Function.comp, e]

private theorem w865845 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) :
    ∀ j (E : w131897 → ZMod (p ^ j)), w369767 E → v645221 L j j E = w851296 W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show v645221 L 0 0 = L.G 0 from rfl, L.zero]
    exact ((w715882 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans
        (w246748 ())).symm
  | j + 1, E, hE => by
    rw [w598445 hE, ← w865845 L j _ (w246462 hE).2.1]
    rfl

theorem w010753 : w322018 := by
  intro p _ _ W _ j l η D L E hE
  exact w865845 L j E hE

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701

namespace w578497
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} [Fintype Γ]

theorem w883080 {x y : (w131897 → Γ) → W.M.F} (h : ∀ E, w369767 E → x E = y E) (hy : w762319 y) : w762319 x where
  eqv g E hE := by rw [h E hE, h _ (hE.w205776 g), hy.eqv g E hE]
  w252960 E hE := h E hE ▸ hy.w252960 E hE

theorem w995287 [AddCommGroup Γ] {x y z : (w131897 → Γ) → W.M.F} (h : ∀ E, w369767 E → x E = y E)
    (hy : Le y z) : Le x z :=
  fun E E' hE => by rw [h _ (show w369767 fun ω => E ω + E' ω from (hE.w153800 id).v206528), h E hE.v206528,
                      hy E E' hE]

theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun E => c • x E where
  eqv g E hE := by rw [smul_comm, hx.eqv g E hE]
  w252960 E hE := (hx.w252960 E hE).smul c

theorem w289471 {j : ℕ} (x : w583508 W j) : pre 1 x = w419586 x :=
  funext fun L => by simp only [pre, w419586, one_smul]

theorem w153544 {j : ℕ} (c : ℝ≥0) (x : w583508 W j) : pre c (fun E => c • x E) = fun E => c • w419586 x E :=
  funext fun L => by simp only [pre, w419586, w903466.w658576]

theorem w907193 {D : v873289 W} {η l : ℝ} (L : w057328 D η l) (i j : ℕ) :
    v645221 L (i + 1) (j + 1) = w419586 (v645221 L i j) := by
  simp only [v645221]

theorem w035409 [NeZero p] [W.IsDense] (w135702 : w561869) {D : v873289 W} {η l : ℝ}
    (w484628 : w080701.w478944 p η l)
    (L : w057328 D η l) : ∀ i j, w762319 (v645221 L i j) ∧ Le (v645221 L i j) (w851296 W)
  | 0, j => ⟨(L.good j).w228972, (L.good j).w963061 w484628⟩
  | i + 1, 0 => ⟨(L.good 0).w228972, (L.good 0).w963061 w484628⟩
  | i + 1, j + 1 => by
    obtain ⟨hn, hle⟩ := w035409 w135702 w484628 L i j
    have h := w135702 (c := 1) hn (by simpa only [one_smul] using hle)
    simp only [w289471, one_smul] at h
    rw [w907193]
    exact ⟨h.1, h.2.1⟩

end w578497

open w578497 in
theorem w446698 (w528064 : w224931) (w135702 : w561869)
    (w528371 : w514330) (w275306 : w364306) : w578497 := by
  intro p _ _ W _ n i j l ρ t J η D L hN w484628 hρ hij hjn
  induction i generalizing j with
  | zero => exact ⟨L.q j, w528064 L hN w484628 hjn hρ⟩
  | succ i ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, hm, hle⟩ := ih (j := j) (by omega) (by omega)
    refine ⟨pre (w999028 η l) q, w528371 hN.w023496 hN.sum hq, ?_⟩
    have eq := w275306 (hN.le.2.1.trans (le_mul_of_one_le_left (by positivity) hρ)) hq.w228972.2.2
    have hu := w035409 w135702 w484628 L i (j + 1)
    have h := w135702 hm (w050165 (hq.w228972.2.2.eqv.smul ρ) l)
    refine ⟨w883080 eq h.1, w995287 eq ?_⟩
    have := h.2.2 _ (w238697 hu.1 l) hle
    rwa [w153544] at this

end w439130.E.w999802

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w340348

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Q : ℕ} {Δ : Type}

theorem w881351 {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (w512847 : Loc Z) (ha : v050344 Z a)
    {V : w131897 → ℤ} (hV : Loc V) {g : w328301} (hg : w205776 g Z = Z) :
    g • w936722 Z x a l V = w936722 Z x a l (w205776 g V) := by
  have loc : Loc (v156606 (x ∘ Z) V) := (w512847.v908891 hV).w966344 fun ω ω' h => by
    simp only [v908891, v156606, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [w936722, w936722, w622988, w497732, ha g hg, smul_comm, w700113 g loc]
  have move : w205776 g (v156606 (x ∘ Z) V) = v156606 (x ∘ w205776 g Z) (w205776 g V) := rfl
  rw [move, hg]

end w340348

open w340348 in
theorem w261461 : w340348 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := w264918 (ZMod (p ^ j)) hs.loc
  have w179931 : v050344 E₀ (w936722 Z x a l (w136914 E₀)) :=
    (w348128 (w136914 E₀) _).mono fun ω ω' h => by simp only [w136914, h]
  obtain ⟨eqv, -⟩ := w621449 h₀ w179931
  refine ⟨w963006 E₀ (w936722 Z x a l (w136914 E₀)), eqv, fun E hE w680519 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.v908891 i₀.2.1) (w680519.1.v908891 w680519.2.1)
    (w063112.w083852 i₀ w680519 (w063112.w664926 h₀ hE) fun _ => rfl)
  have w269027 : w205776 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have w180953 : w205776 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← w269027, w470654 w179931, w881351 l hs.loc hs.fix
      (i₀.1.w966344 fun ω ω' h => by simp only [w136914, h]) w180953]
  rfl

end w439130.E.w999802

end

end
