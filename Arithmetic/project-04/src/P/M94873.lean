module

public import P.M68587

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w695525
open w903466

section w206550
variable {ι : Type} {n : ℕ}
def v440542 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 := ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem w562762 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : v440542 (A + B) l m = v440542 A l m + v440542 B l m := by
  simp only [v440542, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem w297690 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) : A (l, j) ≤ v440542 A l m :=
  (ite_eq_left h).ge.trans (Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j) else 0)
    (fun _ _ => zero_le) (Finset.mem_univ j))
theorem w319529 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ} (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) :
    v440542 A l m = 0 := Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 (h j)

variable [DecidableEq ι]
theorem w050630 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    v440542 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [v440542, Finset.sum_eq_single j₀ (fun j _ e => by simp [e]) (by simp)]
  by_cases e : l = l₀ <;> simp [e]

private theorem w918942 {κ : Type} [DecidableEq κ] (A : κ → ℝ≥0) (q : κ) {t : ℝ≥0} (h : t ≤ A q) :
    ∃ A' : κ → ℝ≥0, A = A' + Pi.single q t ∧ A' q = A q - t ∧ ∀ q' ≠ q, A' q' = A q' := by
  refine ⟨Function.update A q (A q - t), funext fun q' => ?_, by simp, fun q' e => by simp [e]⟩
  rcases eq_or_ne q' q with rfl | e
  · simp [tsub_add_cancel_of_le h]
  · simp [e]

variable [Fintype ι]
private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card
omit [DecidableEq ι] in
private theorem v022012 {A A' : ι × Fin n → ℝ≥0} {q t} (h : A' q = A q - t) (h' : ∀ q' ≠ q, A' q' = A q') :
    size A' ≤ size A ∧ (A q ≠ 0 → t = A q → size A' < size A) := by
  have sub : (Finset.univ.filter fun q => A' q ≠ 0) ⊆ Finset.univ.filter fun q => A q ≠ 0 :=
    Finset.monotone_filter_right _ fun q' _ hq' e => hq' (by
      rcases eq_or_ne q' q with rfl | ne
      · rw [h, e, zero_tsub]
      · rw [h' q' ne, e])
  exact ⟨Finset.card_le_card sub, fun h0 e => Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [h, e]⟩)⟩

theorem w576666 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, v440542 A l (m + i) ≤ v440542 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ N ih =>
  rcases (Finset.univ.filter fun q => A q ≠ 0).eq_empty_or_nonempty with e | ne
  · rw [show A = 0 from funext fun q => by simpa using Finset.filter_eq_empty_iff.1 e (Finset.mem_univ q)]
    exact zero B
  obtain ⟨⟨l, j⟩, hq, max⟩ := Finset.exists_max_image _ (fun q : ι × Fin n => q.2) ne
  replace hq : A (l, j) ≠ 0 := by simpa using hq
  rcases lt_or_ge (j : ℕ) i with hj | hj
  · obtain ⟨A', e, h₁, h₂⟩ := w918942 A (l, j) le_rfl
    have lt := (v022012 h₁ h₂).2 hq rfl
    have := add _ _ _ _ (ih _ (by omega) (A := A') (B := B) (fun l' m => le_trans ?_ (h l' m)) rfl)
      (low l j (A (l, j)) hj)
    · rwa [← e, add_zero] at this
    · rw [e, w562762]; exact le_self_add
  obtain ⟨j', hj', hB⟩ : ∃ j' : Fin n, (j : ℕ) - i ≤ j' ∧ B (l, j') ≠ 0 := by
    by_contra! none
    have := (w297690 A l (Nat.sub_add_cancel hj).le).trans (h l (j - i))
    exact hq (le_zero_iff.1 (this.trans_eq (w319529 none)))
  obtain ⟨A', eA, a₁, a₂⟩ := w918942 A (l, j) (min_le_left _ (B (l, j')))
  obtain ⟨B', eB, b₁, b₂⟩ := w918942 B (l, j') (min_le_right (A (l, j)) _)
  have lt : size A' + size B' < size A + size B := by
    rcases le_total (A (l, j)) (B (l, j')) with hle | hle
    · exact add_lt_add_of_lt_of_le ((v022012 a₁ a₂).2 hq (min_eq_left hle)) (v022012 b₁ b₂).1
    · exact add_lt_add_of_le_of_lt (v022012 a₁ a₂).1 ((v022012 b₁ b₂).2 hB (min_eq_right hle))
  have := add _ _ _ _ (ih _ (hs ▸ lt) (A := A') (B := B') (fun l' m => ?_) rfl)
    (pair l j j' (min (A (l, j)) (B (l, j'))) (by omega))
  · rwa [← eA, ← eB] at this
  rcases le_or_gt (m + i) j with hm | hm
  · have := h l' m
    generalize min (A (l, j)) (B (l, j')) = t at eA eB
    rw [eA, eB, w562762, w562762, w050630, w050630] at this
    simpa only [hm, show m ≤ j' by omega, add_le_add_iff_right] using this
  · refine (w319529 fun k hk => ?_).trans_le zero_le
    have hk' : j < k := hm.trans_le hk
    rw [a₂ _ fun e => hk'.ne' (congrArg Prod.snd e)]
    by_contra hA
    exact (max (l', k) (by simpa using hA)).not_gt hk'
end w206550

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w681938 (κ : ZMod (p ^ n)) (x y : w583508 W n) : Prop :=
  ∀ E E', w369767 (v908891 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem w440379 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    w369767 (v908891 (fun ω => β * E ω + κ * E' ω) E') := by
  obtain ⟨h, h', ind⟩ := w250976.1 hE
  have := ind.w381272 h fun y => β.mulLeft.trans (Equiv.addRight (κ * y))
  exact w250976.2 ⟨this.1, h', this.2⟩
theorem w089268 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (κ : ZMod (p ^ n)) :
    w369767 (v908891 (fun ω => E ω + κ * E' ω) E') := by simpa using w440379 hE 1 κ

theorem w681938.smul {κ : ZMod (p ^ n)} {x y : w583508 W n} (h : w681938 κ x y) (t : ℝ≥0) :
    w681938 κ (fun E => t • x E) fun E => t • y E := fun E E' hE => by rw [← w658576, h E E' hE, w658576]
theorem w681938.mul {κ : ZMod (p ^ n)} {x y : w583508 W n} (h : w681938 κ x y) (χ : ZMod (p ^ n)) : w681938 (κ * χ) x y := by
  have nat : ∀ m : ℕ, w681938 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => exact fun E E' _ => by simp
    | succ m ih =>
      intro E E' hE
      rw [← ih E E' hE, ← h _ E' (w089268 hE (κ * m))]
      simp only [Nat.cast_succ, mul_add, mul_one, add_mul, add_assoc]
  exact ZMod.natCast_zmod_val χ ▸ nat χ.val
theorem w681938.congr {κ : ZMod (p ^ n)} {x y x' y' : w583508 W n} (h : w681938 κ x y) (hx : ∀ E, w369767 E → x' E = x E)
    (hy : ∀ E, w369767 E → y' E = y E) : w681938 κ x' y' := fun E E' hE => by
  rw [hx _ (w250976.1 (w089268 hE κ)).1, hx _ (w250976.1 hE).1, hy _ (w250976.1 hE).2.1,
    h E E' hE]
theorem w860638 {x y : w583508 W n} : w681938 1 x y ↔ Le x y := by simp only [w681938, Le, one_mul]

theorem w483393 {l : ℝ} (T : v501792 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n)
    (h : j ≤ j' + i) : w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (w860638.2 (T.w515524 j j' hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    simpa using w681938.mul (κ := p) (T.w284158 j' hj) χ

variable [W.IsDense] (T : ∀ l : Λ, v501792 D n η l) (h : w733118 p η Λ)
include h
omit T in
theorem w703333 {T : ∀ l : Λ, v501792 D n η l} {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) {x x' y y' : W.M.F}
    (hx : x ∈ v439092 T E) (hx' : x' ∈ v439092 T E) (hy : y ∈ v439092 T E') (hy' : y' ∈ v439092 T E') :
    (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  exact (w986775 ind (w768998 h₁ h hx).1 (w768998 h₁ h hx').1
    (w768998 h₁ h ((w031901 T h₁ h).box _ hx _ hx')).1 (w768998 h₁ h hx).2 (w768998 h₁ h hx').2
    (w768998 h₂ h hy).2 (w768998 h₂ h hy').2).2.2.symm

open Classical in
theorem w870422 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0} (hAB : ∀ l m, v440542 A l (m + i) ≤ v440542 B l m) :
    w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (w691392 T A) (w691392 T B) := by
  have single : ∀ l j t E, w369767 E → w691392 T (Pi.single (l, j) t) E = t • (T l).G (j + 1) E := fun l j t E hE => by
    rw [w092956 T hE h (l, j) fun _ e => by simp [e], Pi.single_eq_same]
  refine w576666 (P := fun A B => w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (w691392 T A) (w691392 T B)) i
    (fun A B A' B' s s' E E' hE => ?_) (fun B E E' _ => by rw [w551830, w551830]) (fun l j t hj => ?_)
    (fun l j j' t hj => ?_) hAB
  · have w745764 := w089268 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    have m := w005155 T
    rw [w952185 T (w250976.1 w745764).1 h, w952185 T (w250976.1 hE).1 h,
      w952185 T (w250976.1 hE).2.1 h, w703333 h w745764 (m _ _) (m _ _) (m _ _) (m _ _),
      w703333 h hE (m _ _) (m _ _) (m _ _) (m _ _), s E E' hE, s' E E' hE]
  · exact ((w483393 (T l) i χ j.2 n.zero_le (by omega)).smul t).congr (single l j t) fun E _ => by
      rw [w551830, (T l).w006941, w903466.v171606]
  · exact ((w483393 (T l) i χ j.2 j'.2 (by omega)).smul t).congr (single l j t) (single l j' t)

theorem w445797 (a : Λ × Fin n → ℝ≥0) : Le (w691392 T a) (w691392 T a) := by
  simpa [w860638] using w870422 T h 0 1 (A := a) fun _ _ => le_rfl

private def w345198 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 := fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

private theorem w106920 (ϱ : ℝ≥0) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w691392 T (w345198 Λ n ϱ) E = ϱ • w381257 Finset.univ fun l => (T l).G n E := by
  have flat := w031901 T hE h
  rw [w691392, flat.w010747 fun q => flat.smul _ _ (w951780 T E q.1 q.2.2), w024786]
  refine w660159 fun l _ => ?_
  cases n with
  | zero => rw [(T l).w006941, w903466.v171606, Finset.univ_eq_empty, w715694]
  | succ m =>
    rw [flat.w191323 (Finset.mem_univ (Fin.last m)) (flat.smul _ _ (w951780 T E l (Fin.last m).2))
      fun j _ e => by rw [w345198, ite_eq_right fun e' => e (Fin.ext (by simpa using e')), w903466.v720974]]
    simp [w345198]

theorem w410997 (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (w691392 T a) fun E => ϱ • w851296 W E := fun E E' hE => by
  have h₂ := (w250976.1 hE).2.1
  have top : w691392 T a (fun ω => E ω + E' ω) ⊞₂ w691392 T (w345198 Λ n ϱ) E' =
      w691392 T a E ⊞₂ w691392 T (w345198 Λ n ϱ) E' := by
    refine w860638.1 ?_ E E' hE
    simpa using w870422 T h 0 1 (A := a) (B := w345198 Λ n ϱ) fun l m => by
      rcases le_or_gt n m with hm | hm
      · exact (w319529 fun j hj => absurd (j.2.trans_le (hm.trans hj)) (lt_irrefl _)).trans_le zero_le
      · have last := w297690 (w345198 Λ n ϱ) l (j := ⟨n - 1, Nat.sub_one_lt hm.ne_zero⟩) (Nat.le_sub_one_of_lt hm)
        rw [w345198, ite_eq_left (Nat.sub_one_add_one hm.ne_zero)] at last
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) ((ha l).trans last)
        split_ifs <;> simp
  have assoc : ∀ L, w369767 (v908891 L E') → w691392 T a L ⊞₂ ϱ • w851296 W E' =
      (w691392 T a L ⊞₂ w691392 T (w345198 Λ n ϱ) E') ⊞₂ ϱ • w647302 D n η Λ E' := fun L hL => by
    obtain ⟨h₁, -, ind⟩ := w250976.1 hL
    have mem := w768998 h₁ h (w005155 T L a)
    rw [← w771580 T h₂ h, w658576, ← w106920 T h ϱ h₂]
    exact (w408906 ind mem.1 mem.2 (w768998 h₂ h (w005155 T E' _)).2
      ((w140289 E').1.smul ϱ _ (w467455 h₂))).2
  beta_reduce
  rw [assoc E hE, assoc _ (by simpa using w089268 hE 1), top]

end w357961.w080701.w695525
