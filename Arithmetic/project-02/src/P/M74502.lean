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
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem w897040 (E : Fin 2 → w131897 → ZMod (p ^ n)) : v918797 ζ E = ζ E (w067306 n ![2, 1]) := rfl
private theorem w962222 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    w903466.w225675 (v918797 ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← w206583, w897040, w788702 h hE]
  norm_num

theorem w823167 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω) :
    let hP := v568159 p (w447294 _) (w954871 ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (v918797 ζ E) ^ 2 ≤ 5 * (n * κ) - w903466.w225675 hP ^ 2 := by
  intro hP
  have three := w563810 W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : v918797 ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [w644264 h hE, ← w394526 h hE, ← h.add E _ _ hE, ← w415159, w897040]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [w601045 h (w644385.1 hE), ← w452300] at three
  have w459039 := w828581 hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, w044525 hP (zeta ζ _), w044525 hP (_ ⊞₂ _)] at w459039
  rw [v758105, w962222 h hE]
  linarith

section w976859
variable (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)))

private def w826621 (q l₁ l₂ : ℕ) : Fin 3 → w131897 → ℕ := ![w454046 q l₁, fun ω => w454046 q l₁ ω + w454046 q l₂ ω, w454046 q l₂]
private theorem w689902 (v : Fin 3) : w080701.w704569 (w826621 q l₁ l₂ v) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [w826621, e₁, e₂]
private def shift (E : Fin 2 → w131897 → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : w131897) : ZMod (p ^ n) :=
  E α ω + ![(w454046 q l₁ ω : ZMod (p ^ n)), w454046 q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem w781414 (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (z v ⊞₂ v687841 W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => w454046 q l₁ ω + w454046 q l₂ ω := hi.2.1.w966344 (w689902 1)
  have carry : dist (w080701.w851296 W fun ω => w454046 q l₁ ω + w454046 q l₂ ω) (w080701.w851296 W fun ω => (w454046 q l₁ ω + w454046 q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((w080701.w705701 loc fun _ _ e => congrArg (· % q) e).trans_le (w458821 loc ?_))
    intro ω
    linarith [w268089 hq l₁ ω, w268089 hq l₂ ω]
  have one := w933315 (z 1) (w501155 W l (w826621 q l₁ l₂ 1)) (z 1) (v687841 W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show v687841 W l q l₁ l₂ 0 = w501155 W l (w826621 q l₁ l₂ 0) from rfl,
    show v687841 W l q l₁ l₂ 2 = w501155 W l (w826621 q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((w903466.v039638 l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem w440663 {g : w354531} (hg : ∀ α, w205776 g (E α) = shift E q l₁ l₂ α)
    (hW : w205776 g (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) = w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (v : Fin 3) :
    g • (w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) = w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := w080701.w250976.1 (w644385.1 hE)
  have u : ∀ v, w369767 (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (w080701.w250976.1 (w082672 (w644385.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (w826621 q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (w689902 v)
  have move : w205776 g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + w826621 q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [w826621, h₀, h₁, add_add_add_comm]
  rw [w080701.w497732, (w653574 l ind.2.1).2.mono (w689902 v) g hW]
  exact (congrArg (· ⊞₂ _) ((w437983 h (u v) g).trans (congrArg _ move))).trans (w847041 h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem w573425 : (w369767 fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) :=
  hi.w381272 hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem w088987 {δ : ℝ}
    (hδ : dist (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ δ) :
    dist (v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := w080701.w707265 hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, w205776 g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ w501155 W l (w826621 q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, w579752 p W g w692289]
    simp only [w440663 h hE hi hg' hW]
  have move : g • (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) = v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂ := by
    rw [w080701.w497732, w392362, (w653574 _ hi.2.1).2 g hW, w897040, h.w163620 E _ g hE, funext hg', w897040]
  have w305471 : dist h₀ (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((w603710 W.mass p w692289 _ _ _).1.trans (w781414 hq hi _)) hδ)
  have w040689 : dist h₀ (g • (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)) = dist h₀ (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) h₀]

include h hE hi in
private theorem w123923 : w903466.w530770 (zeta ζ (E 0)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) = 2 * (n * κ) := by
  have := w175533 h hE hi (w058290 _) (w653574 (3 / 2 * l) hi.2.1) (w067306 n (Pi.single 0 1)) (w067306 n ![2, 1])
  rw [w360789, w788702 h hE, w394526 h hE] at this
  simpa using! this

include h hE in
private theorem w374654 {Δ : Type} {A : w131897 → ZMod (p ^ n)} {Z : w131897 → Δ} (hA : w369767 A) (w142865 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (w080701.v908891 A Z)) (c : ℝ≥0) :
    w903466.w530770 (zeta ζ fun ω => A ω + E 0 ω) (v918797 ζ E ⊞₂ w501155 W c (w080701.v908891 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : w369767 (E 0) := (w080701.w250976.1 (w644385.1 hE)).1
  have u : w369767 (w080701.v908891 A (E 0)) := w080701.w250976.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have w427552 : w080701.w917305 W (w080701.v908891 A Z) (zeta ζ A) := w194690 h hA fun _ _ e => congrArg Prod.fst e
  have fL : w080701.w917305 W (w080701.v908891 A Z) (w501155 W c (w080701.v908891 A Z)) := w653574 c hi.2.1
  have w994276 := w933315 (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (v918797 ζ E ⊞₂ w501155 W c (w080701.v908891 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, w601045 h u, w661912 (zeta ζ A), ← w394526 h hE, w897040, w056883 h hE hi fL] at w994276
  have sq := pow_le_pow_left₀ dist_nonneg w994276 2
  rw [h.prod E _ _ _ _ _ hE hi w427552 fL, h.add E _ _ hE, w661912 (ζ E _), w809199, v758105, v758105,
    w214881 h hA w142865, w883447 h hA, w883447 h (w080701.w250976.1 (w082672 u)).1,
    ← w206583 (_ ⊞₂ _), w175533 h hE hi fL fL, w206583, w206583] at sq
  rw [w897040]
  linarith

include h hE hq hi in
private theorem w838358 (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    w903466.w530770 (zeta ζ (shift E q l₁ l₂ 0)) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have w741525 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, w166180, hA, w142865, hY, w305471⟩ := w144128 (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace w305471 := w305471.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have w176568 : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((w340956 h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : w080701.w704569 (w080701.v908891 Y (w454046 q l₂))
      (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n))) (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂))) := fun ω ω' e => by
    simp only [w080701.v908891, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have w942221 : w080701.w704569 (w080701.v908891 (fun ω => (Y ω : ZMod (p ^ n))) (w080701.v908891 (fun ω => Y ω / p ^ n) (w454046 q l₂)))
      (w080701.v908891 Y (w454046 q l₂)) := fun ω ω' e => by
    simp only [w080701.v908891, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := w374654 h hE hA w142865 (hY.mono (fun _ _ e => e) w942221) (3 / 2 * l)
  rw [show w501155 W _ _ = w501155 W _ (w080701.v908891 Y (w454046 q l₂)) from congrArg (_ • ·) (w080701.w715882 w942221 back)] at exact
  have w093729 : w369767 (shift E q l₁ l₂ 0) := (w080701.w250976.1 (w644385.1 (w573425 hE hi).1)).1
  have w335119 : w369767 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (w080701.w250976.1 (w082672 (w080701.w250976.2
    ⟨hA, (w080701.w250976.1 (w644385.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (w942221 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have w287158 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (w489518 h w093729 w335119).trans (mul_le_mul_of_nonneg_left (w176568
      (w080701.w304879 ((w093729.1.v908891 w335119.1).comp fun x => x.1 - x.2) 0) (w814336 _)
      ((w344807 fun ω hω e => hω ?_).trans w305471) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have w312980 : ∀ {Z : w131897 → ℕ}, (∀ ω, Z ω < q) → (Set.range (w080701.v908891 Z (w454046 q l₂))).ncard ≤ q ^ 2 := fun w512847 => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [w512847 ω, w268089 hq]
  have w006342 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have w309973 : dist (w392362 W l q l₁ l₂) (w501155 W (3 / 2 * l) (w080701.v908891 Y (w454046 q l₂))) ≤ 3 * l * η := by
    have h₁ := w176568 (w080701.w956931 hi.2.1 hY.2.1 (w312980 (w268089 hq l₁))) (w814336 _)
      ((w344807 fun ω hω e => hω (Prod.ext e rfl)).trans w305471) (Real.log_natCast_nonneg _) w006342
    have h₂ := w176568 (w080701.w956931 hY.2.1 hi.2.1 (w312980 w166180)) (w814336 _)
      ((w344807 fun ω hω e => hω (Prod.ext e.symm rfl)).trans w305471) (Real.log_natCast_nonneg _) w006342
    have swap := w080701.w899499 (hY.2.1.v908891 hi.2.1) (Z' := w080701.v908891 (w080701.v908891 (w454046 q l₁) (w454046 q l₂)) (w080701.v908891 Y (w454046 q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (w101078 W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have w951349 : w903466.w225675 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have w748021 : 0 ≤ n * κ := w883447 h w093729 ▸ sq_nonneg _
    have h₁ : w903466.w225675 (v918797 ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [w962222 h hE, mul_pow, Real.sq_sqrt w748021]; linarith) (by positivity) |>.2
    have h₂ : w903466.w225675 (w392362 W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(w759707 W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt w741525]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) w741525]) (by positivity) |>.2
    have h₃ := w933315 (v918797 ζ E) (w392362 W l q l₁ l₂) 0 0
    rw [w360789] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := w000746 (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := w000746 (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
    (v918797 ζ E ⊞₂ w501155 W (3 / 2 * l) (w080701.v908891 Y (w454046 q l₂)))
  have dp := w933315 (v918797 ζ E) (w392362 W l q l₁ l₂) (v918797 ζ E) (w501155 W (3 / 2 * l) (w080701.v908891 Y (w454046 q l₂)))
  rw [dist_self, zero_add] at dp
  rw [w044525 (_ ⊞₂ _), w044525 (_ ⊞₂ _)] at c₁
  rw [w282421 h w335119] at c₂
  replace c₁ := c₁.trans (mul_le_mul w951349 w287158 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans w309973) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end w976859

theorem w889149 (h : w216828 ζ κ κ₁ l) {E : Fin 2 → w131897 → ZMod (p ^ n)} (hE : w369767 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (w080701.v908891 (w454046 q l₁) (w454046 q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (v568159 p (w447294 _) (fun v => w954871 ζ E v ⊞₂ v687841 W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨w745764, hi'⟩ := w573425 hE hi
  have w994276 := w000746 (zeta ζ (shift E q l₁ l₂ 0)) (v918797 ζ (shift E q l₁ l₂) ⊞₂ w392362 W l q l₁ l₂)
    (v918797 ζ E ⊞₂ w392362 W l q l₁ l₂)
  rw [w123923 h w745764 hi', w282421 h (w080701.w250976.1 (w644385.1 w745764)).1] at w994276
  linarith [w838358 h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (w088987 h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end w357961.w075803
