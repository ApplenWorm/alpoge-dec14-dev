module
public import P.M36938
public import P.M52403
public import P.M19729

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open w439130.V.w618655 w808686

structure w771794 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  w564485 : v483322 G
  w018069 : w140969 G
  sections : w715775 G
  w290733 : V.w214750.w104254 G
  cones : w267325 G M₁
  frames : w770433 M₂ fun g n M d => G (g + n + M) * d
  separates : w077684 M₃
  harmonic : w858332 M₃ G
  w643439 : w102377 M₃ G

structure w836271 : Prop where
  w727006 : w648276
  diagonal : w074458
  invertible : w793959
  volume : w307469
  form : w204743
  w939576 : w168079
  point : w673661
  chain : w052728
  minor : w824930
  w324956 : w023806
  w864399 : w770598
  w382262 : w607030
  projection : w827218
  levelZero : w788409
  sections : w397952
  kernel : w939290
  w290733 : w774522
  w630204 : w872542
  step : w946554
  all : w266858
  evaluation : w249991
  w122260 : w908346
  w691511 : w816889
  shape : w295731
  change : w133341
  flat : w780773
  rank : w425428
  w703057 : w308576
  roots : w881748
  positivity : w571622
  w199792 : w561101
  sized : w100955
  w908309 : w273462
  w122511 : w125629
  w046266 : w533257
  complex : w997316
  points : w331952
  top : w082774

def w844262 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := w194281 (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (w368497 (max g 2) N))

theorem w079513 (S : w836271) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : w767388 G)
    (h : w855058 G (w771794 M₁ M₂ M₃)) :
    w071044 (w844262 M₁ M₂ M₃) fun g n M d => w126701^[6] G (g + n + M + d) := by
  have good : ∀ i, w767388 (w126701^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.w727006 _ ih).2.2.1
  have J : ∀ i j, v383889 1 (w126701^[i] G) (w126701^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.w727006 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (w126701^[i] G) (w126701^[1 + j + i] G) := fun i j =>
    ((S.w727006 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, w771794 M₁ M₂ M₃ (w126701^[i] G) := fun i =>
    h _ (by simpa using ((S.w727006 _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, w247482 (w126701^[i] G) := fun i => ⟨(I i).w564485.1, (I i).w564485.2.1, (I i).w564485.2.2.1⟩
  have zero := S.levelZero (S.w382262 (S.w324956 S.chain) S.w864399) _ _ (L 1 0) (I 1).w564485 (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).w564485)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.w939576 _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).w564485 point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).w564485 zero)
    (S.w290733 _ _ (L 0 2) (I 0).w564485 (I 0).w290733) (S.w630204 _ _ (L 0 2) (I 0).w564485)
  have w046266 := S.w046266 S.w703057 (w716530 (S.w691511 S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.w122260) S.rank) S.roots _ _ (L 1 3) (A 1) (S.w122511 _ _ (L 0 0) (A 0) (I 0).w018069)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).w643439
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).w643439)
  exact S.top S.diagonal S.w908309 _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.w199792 _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    w046266 points (S.all _ _ (J 4 0) step)

end w439130.w611278.w960669
