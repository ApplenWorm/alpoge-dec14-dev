import P.M74285
import P.M19347
import P.M31879
import P.M36795

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

private theorem w228671 {α β : Type} [Fintype α] [Fintype β] {V : w131897 → α} (h : w369767 V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : w369767 fun ω => f (V ω) :=
  w368836.w879404 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem w223338 {Γ Δ : Type} {K : Type} [Field K] {W : w058570 K} [W.IsDense] {Z : w131897 → Γ} {Z' : w131897 → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : w521195 x) (hx : v050344 Z x) (hy : v050344 Z' y) (hy' : v050344 Z' y') :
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
  have hA : w369767 (v908891 N (v908891 N' (v908891 L' S))) := w228671 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : w369767 (v908891 N' (v908891 N (v908891 S L'))) := w228671 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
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
      rw [hF', ← w658576, ← w658576, ← w658576, ← (w878789 (w853003.symm.mono w774227 (w894829.w656511 _))).1,
        w715882 w499205 w981578, (w878789 w509628).1, (w878789 (iB'.mono (w894829.w656511 _) (w894829.w918754 _ _))).1]
    have o₁ : w704569 S (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : w704569 N' (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have w165681 : w704569 L' (v908891 N' (v908891 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have w434325 : v050344 (v908891 N' (v908891 L' S)) (l • w851296 W S ⊞₂ l • a) := (w140289 _).1.box _ (w249014.mono o₁) _ ((w549333 l).mono o₂)
    have w227490 : v050344 (v908891 N' (v908891 L' S)) (Q ⊞₂ s • a) := (w140289 _).1.box _ (w268104.mono w165681) _ ((w549333 s).mono o₂)
    have prod := (w986775 w816853 (w173738.smul l) (w173738.smul s) (by rw [w224828]; exact w173738.smul _) (w549333 l) (w549333 s)
      (w249014.mono (w894829.w240671 _ _)) (w268104.mono (w894829.w918754 _ _))).2.2
    rw [pre, w658576, smul_smul, w661912 _ Q, ← hs, ← w539883.w752517,
      w661912 (Q ⊞₂ s • a ⊞₂ l • a) F', w661912 (Q ⊞₂ s • a) (l • a),
      ← w223338 w853003 w824006 w461042 ((w549333 l).mono w774227) w387513, w661912 F' (l • a), split,
      w223338 iA nb fb (w249014.mono o₁) ((w549333 l).mono o₂), w223338 iA nb fb w434325 w227490, w661912 (l • w851296 W S) (l • a),
      w661912 Q (s • a), prod, w224828, add_comm l s, w661912 (l • w851296 W S) Q]

  have fU : v050344 (v908891 L L') (Q ⊞₂ l • w851296 W S) := (w140289 _).1.box _ (w268104.mono (w894829.w240671 _ _)) _
    (w249014.mono fun _ _ e => by simp only [v908891, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have w808138 : w704569 E (v908891 N L) := fun _ _ e => (w660867 j).1 e
  have w745565 : w704569 (v908891 N L) E := fun _ _ e => by simp only [v908891, N, L, Function.comp, e]
  calc v551651 W l (fun E => ρ • pre R q E) E = w831599 E (ρ • pre R q E' ⊞₂ F') := w295944 w006562 l u
    _ = w831599 (v908891 N L) (l • w851296 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • w851296 W S))) := by rw [key, w542026 w808138 w745565]
    _ = l • w851296 W N ⊞₂ w831599 L (Q ⊞₂ l • w851296 W S) :=
      w164964 iC w680921 (w894829.w918754 _ _) nb fb (w173738.smul _) (w549333 _) fU
    _ = pre l (v551651 W l fun E => ρ • q E) E := by rw [pre, w295944 eqv l w591834]

end w439130.E.w999802
