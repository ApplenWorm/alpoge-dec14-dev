module
public import P.M56185
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace w883580.w825613.w175802

theorem w659204 (γ e : ℝ) : v872073 γ e 0 = 0 := rfl

theorem w011464 (γ e : ℝ) (N : ℕ) : v872073 γ e (N + 1) = v384309 γ e (v872073 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem w201473 (γ : ℝ) (om : ℕ → ℝ) : w742702 γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem w283546 (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : w742702 γ om (i + 1) = om i := by
  simp [w742702]

theorem w605384 {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem w776361 {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem w000637 {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem v734543 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ v384309 γ e om i := by
  have h1 := le_max_right ((w742702 γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [v384309, w321511, w136937]
  linarith

theorem w812681 {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (v384309 γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : w742702 γ om (i + 1) ≤ w742702 γ om i := by
    rw [w283546]
    cases i with
    | zero => rw [w201473]; linarith [le_max_right γ 0]
    | succ k => rw [w283546]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((w742702 γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((w742702 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [v384309, w321511, w136937]
  linarith

theorem w660436 {γ : ℝ} {om w506945 : ℕ → ℝ} (h : ∀ i, om i ≤ w506945 i) (i : ℕ) : w742702 γ om i ≤ w742702 γ w506945 i := by
  cases i with
  | zero => rw [w201473, w201473]; linarith [h 0]
  | succ k => rw [w283546, w283546]; exact h k

theorem v797504 {γ e : ℝ} {om w506945 : ℕ → ℝ} (h : ∀ i, om i ≤ w506945 i) (i : ℕ) :
    v384309 γ e om i ≤ v384309 γ e w506945 i := by
  have hp := w660436 (γ := γ) h i
  have a1 : max ((w742702 γ om i + om i) / 2 - e) 0 ≤ max ((w742702 γ w506945 i + w506945 i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((w506945 i + w506945 (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [v384309, w321511, w136937]
  linarith

theorem w760842 {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : v384309 γ e' om i ≤ v384309 γ e om i := by
  have a1 : max ((w742702 γ om i + om i) / 2 - e') 0 ≤ max ((w742702 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [v384309, w321511, w136937]
  linarith

theorem w371894 {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : v384309 γ 0 om i - e ≤ v384309 γ e om i := by
  have a1 := w776361 (x := (w742702 γ om i + om i) / 2) he
  have a2 := w776361 (x := (om i + om (i + 1)) / 2) he
  simp only [v384309, w321511, w136937, sub_zero]
  linarith

theorem w782683 {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    v384309 γ 0 om i - c ≤ v384309 γ 0 (fun k => om k - c) i := by
  have hp : w742702 γ (fun k => om k - c) i = w742702 γ om i - c := by
    cases i with
    | zero => rw [w201473, w201473]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [w283546, w283546]
  have a1 := w776361 (x := (w742702 γ om i + om i) / 2) hc
  have a2 := w776361 (x := (om i + om (i + 1)) / 2) hc
  rw [show (w742702 γ om i + om i) / 2 - c = (w742702 γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [v384309, w321511, w136937, sub_zero, hp]
  linarith

theorem w387669 {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    v384309 γ 0 (fun k => γ * om k) i = γ * v384309 1 0 om i := by
  have hp : w742702 γ (fun k => γ * om k) i = γ * w742702 1 om i := by
    cases i with
    | zero =>
      rw [w201473, w201473, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [w283546, w283546]
  simp only [v384309, w321511, w136937, sub_zero, hp]
  rw [show (γ * w742702 1 om i + γ * om i) / 2 = γ * ((w742702 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    w000637 hγ, w000637 hγ]
  ring

theorem w536109 (γ e : ℝ) (N i : ℕ) : 0 ≤ v872073 γ e N i := by
  cases N with
  | zero => simp [w659204]
  | succ N => rw [w011464]; exact v734543 _ _ _ _

theorem w333601 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (v872073 γ e N) := by
  induction N with
  | zero => intro a b _; simp [w659204]
  | succ N ih => rw [w011464]; exact w812681 ih

theorem w841860 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : v872073 γ e N i ≤ v872073 γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [w659204, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : w742702 γ (v872073 γ e N) i ≤ w742702 γ (v872073 γ e N) (i + 1) + max γ 0 := by
      rw [w283546]
      cases i with
      | zero => rw [w201473]
      | succ k => rw [w283546]; exact ih k
    have a1 := w605384 hg (show (w742702 γ (v872073 γ e N) i + v872073 γ e N i) / 2 - e ≤
      (w742702 γ (v872073 γ e N) (i + 1) + v872073 γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := w605384 hg (show (v872073 γ e N i + v872073 γ e N (i + 1)) / 2 - e ≤
      (v872073 γ e N (i + 1) + v872073 γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [w011464]
    simp only [v384309, w321511, w136937]
    linarith

theorem w948347 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : v872073 γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, v872073 γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [w659204]
    | succ N ih =>
      have n0 := w536109 γ e N 0
      have n1 := w536109 γ e N 1
      have a1 : v872073 γ e N 1 ≤ v872073 γ e N 0 := w333601 he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have w747348 : w321511 γ e (v872073 γ e N) 0 ≤ (v872073 γ e N 0 + max γ 0 + v872073 γ e N 0) / 2 := by
        unfold w321511; rw [w201473]; exact max_le (by linarith) (by linarith)
      have w583709 : w136937 e (v872073 γ e N) 0 ≤ (v872073 γ e N 0 + v872073 γ e N 1) / 2 := by
        show max ((v872073 γ e N 0 + v872073 γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : v872073 γ e (N + 1) 0 = (w321511 γ e (v872073 γ e N) 0 + w136937 e (v872073 γ e N) 0) / 2 := by
        rw [w011464]; rfl
      rw [ht]
      push_cast
      linarith
  exact (w333601 he N (Nat.zero_le i)).trans (h0 N)

theorem w394039 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : v872073 γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [w011464, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : w742702 γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [w201473, hg]; simp
      | succ k => rw [w283546]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((w742702 γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem w879959 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => v872073 (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [w659204, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => w742702 (γ μ) (v872073 (γ μ) e N) i := by
      cases i with
      | zero => simp only [w201473]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [w283546]; exact ih k
    have hx : Measurable fun μ => max ((w742702 (γ μ) (v872073 (γ μ) e N) i + v872073 (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((v872073 (γ μ) e N i + v872073 (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [w011464, v384309, w321511, w136937]
    exact (hx.add hy).div_const 2

theorem w725648 {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : v872073 γ 0 N = fun i => γ * v872073 1 0 N i := by
  induction N with
  | zero => funext i; simp [w659204]
  | succ N ih => rw [w011464, w011464, ih]; funext i; exact w387669 hγ _ i

theorem w226199 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : v872073 γ e N i ≤ v872073 γ 0 N i := by
  induction N generalizing i with
  | zero => simp [w659204]
  | succ N ih =>
    rw [w011464, w011464]
    exact (w760842 he _ i).trans (v797504 ih i)

theorem w851082 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : v872073 γ 0 N i - e * N ≤ v872073 γ e N i := by
  induction N generalizing i with
  | zero => simp [w659204]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := w782683 (γ := γ) hc (v872073 γ 0 N) i
    have h2 := v797504 (γ := γ) (e := 0) (om := fun k => v872073 γ 0 N k - e * N) (w506945 := v872073 γ e N)
      (fun k => by show v872073 γ 0 N k - e * N ≤ v872073 γ e N k; linarith [ih k]) i
    have h3 := w371894 (γ := γ) he (v872073 γ e N) i
    rw [w011464, w011464]
    push_cast
    linarith

theorem w364302 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * v872073 1 0 N i - e * N ≤ v872073 γ e N i ∧ v872073 γ e N i ≤ γ * v872073 1 0 N i := by
  have hs : v872073 γ 0 N i = γ * v872073 1 0 N i := by rw [w725648 hγ N]
  exact ⟨hs ▸ w851082 he N i, hs ▸ w226199 he N i⟩

theorem w773413 {γ γ' D : ℝ} {om w506945 : ℕ → ℝ} (h : ∀ i, |om i - w506945 i| ≤ D) (i : ℕ) :
    |w742702 γ om i - w742702 γ' w506945 i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [w201473, w201473, show om 0 + max γ 0 - (w506945 0 + max γ' 0) = (om 0 - w506945 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [w283546, w283546]; linarith [h k]

theorem w639887 {γ γ' e D : ℝ} {om w506945 : ℕ → ℝ} (h : ∀ i, |om i - w506945 i| ≤ D) (i : ℕ) :
    |v384309 γ e om i - v384309 γ' e w506945 i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (w773413 (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((w742702 γ om i + om i) / 2 - e) ((w742702 γ' w506945 i + w506945 i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(w742702 γ om i + om i) / 2 - e - ((w742702 γ' w506945 i + w506945 i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have w066881 := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((w506945 i + w506945 (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((w506945 i + w506945 (i + 1)) / 2 - e)| ≤ D)
  have w197437 := abs_le.1 m1
  have w934913 := abs_le.1 w066881
  simp only [v384309, w321511, w136937]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem w156699 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |v872073 γ e N i - v872073 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [w659204]
  | succ N ih =>
    rw [w011464, w011464]
    refine (w639887 ih i).trans (le_of_eq ?_)
    push_cast
    ring

end w883580.w825613.w175802
