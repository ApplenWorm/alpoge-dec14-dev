module
public import P.M54745
import P.M35848
import P.M88747

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466 w110713

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def w954871 (ζ : w745122 W n) (E : Fin 2 → w131897 → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def v918797 (ζ : w745122 W n) (E : Fin 2 → w131897 → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem w452300 (E : Fin 2 → w131897 → ZMod (p ^ n)) :
    w954871 ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem w897040 (E : Fin 2 → w131897 → ZMod (p ^ n)) : v918797 ζ E = ζ E (w067306 n ![2, 1]) := rfl

private theorem w738347 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    v918797 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [w897040, e, w415159, h.add _ _ _ hE, w394526 h hE, w644264 h hE]

private theorem w962222 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    w903466.w225675 (v918797 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← w903466.w206583, w897040, w788702 h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem w823167 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    let hP := v568159 p (w447294 _) (w954871 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (v918797 ζ E) ^ 2 ≤ 5 * (n * κ) - w903466.w225675 hP ^ 2 := by
  intro hP
  have w388695 : w080701.w369767 (w080701.v908891 (E 0) (E 1)) :=
    w080701.w063112.w523873 hE (finTwoArrowEquiv _)
  have three := w563810 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [w601045 h w388695, ← w452300] at three
  have sup := w828581 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← w738347 h hE] at sup
  have le : w903466.w225675 hP ^ 2 ≤ w903466.w530770 hP (v918797 ζ E) := by
    rw [w903466.w044525 hP, w903466.w044525 hP] at sup
    exact three.trans sup
  rw [w903466.v758105, w962222 h hE]
  linarith

private def w826621 (q l₁ l₂ : ℕ) : Fin 3 → w131897 → ℕ := ![w454046 q l₁, fun ω => w454046 q l₁ ω + w454046 q l₂ ω, w454046 q l₂]

private theorem w689902 {q l₁ l₂ : ℕ} (v : Fin 3) :
    w080701.w704569 (w826621 q l₁ l₂ v) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [w826621, e₁, e₂]

private theorem w168918 (q l₁ l₂ : ℕ) : w080701.Loc (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) := ⟨_, w020749⟩

omit [NeZero p] in
private theorem w322739 {q l₁ l₂ : ℕ} :
    w392362 W l q l₁ l₂ = w501155 W (3 / 2 * l) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) := rfl

private def shift (E : Fin 2 → w131897 → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : w131897) : ZMod (p ^ n) :=
  E α ω + ![(w454046 q l₁ ω : ZMod (p ^ n)), w454046 q l₂ ω] α

omit [Fact p.Prime] in
private theorem w164034 {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) (v : Fin 3) :
    w369767 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      w080701.w704569 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := w080701.w834876.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(w080701.w250976.1 (w110713.w082672 (w110713.w644385.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem w573425 {E : Fin 2 → w131897 → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : w369767 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) :
    (w369767 fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) :=
  hi.w381272 hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem w083346 {E : Fin 2 → w131897 → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : w369767 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) :
    ∃ g : w354531, (∀ α, w205776 g (E α) = shift E q l₁ l₂ α) ∧
      w205776 g (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) = w080701.v908891 (w454046 q l₁) (w454046 q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := w080701.w707265 hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem w123923 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) :
    w903466.w530770 (zeta ζ (E 0)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) = 2 * (n * κ) := by
  have e := w175533 h hE hi (w058290 _) (w653574 (3 / 2 * l) (w168918 q l₁ l₂))
    (w067306 n (Pi.single 0 1)) (w067306 n ![2, 1])
  rw [w903466.w360789, w903466.w468558, add_zero, w788702 h hE, w394526 h hE] at e
  rw [w322739,
    w897040 (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem w374654 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {Δ : Type} {A : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ} (hA : w369767 A) (w142865 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (w080701.v908891 A Z)) (c : ℝ≥0) :
    w903466.w530770 (zeta ζ fun ω => A ω + E 0 ω) (v918797 ζ E ⊞₂ w501155 W c (w080701.v908891 A Z)) ≤ c * (n * κ₁) := by
  have u0 : w369767 (E 0) := (w080701.w834876.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (w080701.w063112.w918754 A Z)).symm
  have w381272 := w601045 h (w080701.w250976.2 ⟨hA, u0, i0⟩)
  have w508085 : w080701.Loc (w080701.v908891 A Z) := hA.1.v908891 w142865.2.1
  have w427552 := w194690 h hA (w080701.w063112.w918754 A Z)
  have fL := w653574 (W := W) c w508085
  have both := w175533 h hE hi w427552 fL (w067306 n (Pi.single 0 1)) (w067306 n ![2, 1])
  have one := w175533 h hE hi (w058290 _) fL (w067306 n (Pi.single 0 1)) (w067306 n ![2, 1])
  rw [w394526 h hE, ← w897040 (ζ := ζ) E, w214881 h hA w142865] at both
  rw [w394526 h hE, ← w897040 (ζ := ζ) E, w903466.w360789, w903466.w468558, add_zero] at one
  have sup := w903466.w828581 (v918797 ζ E ⊞₂ w501155 W c (w080701.v908891 A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [w381272, w903466.w661912 (zeta ζ A), w903466.w044525 _ (zeta ζ (E 0) ⊞₂ _), both,
    w903466.w044525 _ (zeta ζ (E 0)), one, w903466.w044525] at sup
  linarith

omit [NeZero p] in
private theorem w781414 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (z v ⊞₂ v687841 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have w038678 : ∀ v, dist (z v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (z v ⊞₂ v687841 W l q l₁ l₂ v) ≤
      dist (w501155 W l (w826621 q l₁ l₂ v)) (w501155 W l (w845315 q l₁ l₂ v)) := fun v => by
    rw [w945494]
    simpa using w903466.w933315 (z v) (w501155 W l (w826621 q l₁ l₂ v)) (z v) (w501155 W l (w845315 q l₁ l₂ v))
  have w915773 : w080701.Loc (fun ω => w454046 q l₁ ω + w454046 q l₂ ω) := (w168918 q l₁ l₂).w966344 (w689902 1)
  have w093939 : w080701.Loc fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q := w915773.comp (· % q)
  have w286148 : w080701.H (w080701.v908891 (fun ω => w454046 q l₁ ω + w454046 q l₂ ω) fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q) =
      w080701.H (fun ω => w454046 q l₁ ω + w454046 q l₂ ω) :=
    le_antisymm (w080701.w899499 w915773 fun _ _ e => by simp only [w080701.v908891, e])
      (w080701.w899499 (w915773.v908891 w093939) (w080701.w063112.w918754 _ _))
  have carry := w110713.w458821 w915773 (q := q) fun ω => by
    have := w110713.w268089 hq l₁ ω; have := w110713.w268089 hq l₂ ω; omega
  have mid : dist (w501155 W l fun ω => w454046 q l₁ ω + w454046 q l₂ ω) (w501155 W l fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (w101078 W l w915773 w093939).trans ?_
    rw [w286148, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := w038678 0
  have e1 := w038678 1
  have e2 := w038678 2
  simp only [w826621, w845315, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem w440663 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) {g : w354531}
    (hg : ∀ α, w205776 g (E α) = shift E q l₁ l₂ α)
    (hW : w205776 g (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) = w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (v : Fin 3) :
    g • (w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) = w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := w164034 hE v
  have w034092 : w205776 g (w826621 q l₁ l₂ v) = w826621 q l₁ l₂ v := funext fun ω =>
    w689902 v _ _ (congrFun hW ω)
  have w915773 := (w168918 q l₁ l₂).w966344 (w689902 (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (w826621 q l₁ l₂ v) := hi.mono hf (w689902 v)
  have w043798 : w205776 g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (w826621 q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [w205776, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [w826621, a0, a1]
    ring
  have w011396 : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [w080701.w497732, w452300, w848454 W g l w915773, w034092, w011396, w437983 h hu g, w043798]
  exact w847041 h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem w088987 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) {δ : ℝ}
    (hδ : dist (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ δ) :
    dist (v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := w083346 hE hi
  have w305471 : dist (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have w994276 := (w603710 W.mass p w692289 (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v))
      (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (w781414 hq (w954871 ζ E))
    linarith [dist_triangle
      (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)]
  have w969852 : g • v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [w579752 p W g w692289]
    congr 1
    funext v
    exact w440663 h hE hi hg hW v
  have w029182 : g • (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) = v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂ := by
    rw [w080701.w497732, w897040 (ζ := ζ) E, h.w163620 E _ g hE,
      show (fun α => w205776 g (E α)) = shift E q l₁ l₂ from funext hg,
      ← w897040 (ζ := ζ) (shift E q l₁ l₂), w322739,
      w848454 W g _ (w168918 q l₁ l₂), hW]
  rw [← w029182]
  have w881442 := dist_triangle (g • (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂))
    (g • v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
  rw [_root_.dist_smul, w969852] at w881442
  linarith [dist_comm (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
    (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem w690524 {Z : w131897 → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem w086291 {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [w110713.w340956 h0 h hε' ha hab]

private theorem w838358 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    w903466.w530770 (zeta ζ (shift E q l₁ l₂ 0)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have w261572 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have w741525 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have w394607 : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ w261572]; push_cast; linarith
  obtain ⟨Y, w166180, hA, w142865, w676859, hpr⟩ := w110713.w144128 (N := p ^ n) hq hl hN hi
  have w785533 := hpr.trans w394607
  have w332288 := w168918 q l₁ l₂
  have w442218 : w080701.Loc (w080701.v908891 Y (w454046 q l₂)) := w676859.2.1
  have hi' : Indep (fun ω α => E α ω) (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n)))
      (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂))) :=
    w676859.mono (w080701.w063112.w656511 _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := w374654 h hE hA w142865 hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : w369767 (E 0) := (w080701.w834876.1 hE).1 0
  have us : w369767 (shift E q l₁ l₂ 0) := (w080701.w834876.1 (w573425 hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (w080701.w063112.w918754 _ _)).symm
  have w977908 : w369767 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (w080701.w250976.1 (w110713.w082672 (w080701.w250976.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (w489518 h us w977908).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((w454046 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have w415785 : w080701.Loc fun ω => ((w454046 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (w332288.v908891 w442218).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have w184345 : (w080701.v780494 fun ω => ((w454046 q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (w110713.w344807 fun ω w713276 heq => w713276 (by rw [heq, sub_self])).trans w785533
    rw [e]
    refine (w080701.w304879 w415785 0).trans (w086291 (w110713.w814336 _) w184345 hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have w034772 := w962222 h hE
  have w748021 : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (w903466.w225675 (v918797 ζ E))]
  have w086941 := (w759707 W l hq hl).1
  have w155007 := Real.sq_sqrt w748021
  have sq := Real.sq_sqrt w741525
  have w716020 : w903466.w225675 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have w881442 : w903466.w225675 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ w903466.w225675 (v918797 ζ E) + w903466.w225675 (w392362 W l q l₁ l₂) := by
      have := w903466.w933315 (v918797 ζ E) (w392362 W l q l₁ l₂) 0 0
      rwa [w903466.w360789] at this
    have a : w903466.w225675 (v918797 ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 ?_
      rw [w034772, mul_pow, w155007]
      linarith
    have b : w903466.w225675 (w392362 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 ?_
      rw [w086941, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) w741525
      linarith
    linarith
  have w845141 : w501155 W (3 / 2 * l) (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n)))
      (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂))) = w501155 W (3 / 2 * l) (w080701.v908891 Y (w454046 q l₂)) := by
    unfold w501155
    refine congrArg _ (w080701.w715882 (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [w080701.v908891, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have w714881 : (w080701.v780494 fun ω => w080701.v908891 (w454046 q l₁) (w454046 q l₂) ω ≠ w080701.v908891 Y (w454046 q l₂) ω) ≤ ε :=
    (w110713.w344807 fun ω w713276 heq => w713276 (by simp [w080701.v908891, heq])).trans w785533
  have w477749 : (w080701.v780494 fun ω => w080701.v908891 Y (w454046 q l₂) ω ≠ w080701.v908891 (w454046 q l₁) (w454046 q l₂) ω) ≤ ε :=
    (w110713.w344807 fun ω w713276 heq => w713276 (by simp [w080701.v908891, heq])).trans w785533
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul w261572.ne' w261572.ne']
    linarith
  have w178838 : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have w021946 := w690524 (Z := w080701.v908891 (w454046 q l₁) (w454046 q l₂)) fun ω =>
    ⟨w110713.w268089 hq l₁ ω, w110713.w268089 hq l₂ ω⟩
  have w962793 := w690524 (Z := w080701.v908891 Y (w454046 q l₂)) fun ω => ⟨w166180 ω, w110713.w268089 hq l₂ ω⟩
  have swap : w080701.H (w080701.v908891 (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (w080701.v908891 Y (w454046 q l₂))) =
      w080701.H (w080701.v908891 (w080701.v908891 Y (w454046 q l₂)) (w080701.v908891 (w454046 q l₁) (w454046 q l₂))) :=
    le_antisymm (w080701.w899499 (w442218.v908891 w332288) fun _ _ e => by
        simp only [w080701.v908891] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (w080701.w899499 (w332288.v908891 w442218) fun _ _ e => by
        simp only [w080701.v908891] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (w080701.w956931 w332288 w442218 w021946).trans (w086291 (w110713.w814336 _) w714881 hε' w178838 lq)
  have t₂ := (w080701.w956931 w442218 w332288 w962793).trans (w086291 (w110713.w814336 _) w477749 hε' w178838 lq)
  rw [← swap] at t₂
  have w237790 : dist (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
      (v918797 ζ E ⊞₂ w501155 W (3 / 2 * l) (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n)))
      (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂)))) ≤ 3 * l * √B := by
    refine (w903466.w933315 _ _ _ _).trans ?_
    rw [dist_self, zero_add, w845141, w322739]
    refine (w101078 W _ w332288 w442218).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := w903466.w097848 (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) 0
  have q₂ := w903466.w097848 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
    (v918797 ζ E ⊞₂ w501155 W (3 / 2 * l) (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n)))
      (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂))))
  simp only [w903466.w087532, w903466.w468558, sub_zero, add_zero] at q₁ q₂
  have w733626 : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := w282421 h w977908
  rw [w733626] at q₂
  have m₁ := mul_le_mul d₁ w716020 (w903466.w603083 _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left w237790 (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) 0 = w903466.w225675 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : w903466.w530770 (zeta ζ (shift E q l₁ l₂ 0)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem w889149 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := w573425 hE hi
  have lower := w123923 h hs his
  have upper := w838358 h hE hq hl hi hε hε'
  have four := w088987 h hE hq hi hδ
  have w098123 := w903466.w097848 (zeta ζ (shift E q l₁ l₂ 0)) 0 (v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂)
    (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
  simp only [w903466.w468558, sub_zero, add_zero] at w098123
  have w733626 : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := w282421 h ((w080701.w834876.1 hs).1 0)
  rw [w733626] at w098123
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end w357961.w075803
