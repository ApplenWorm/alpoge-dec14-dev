import P.M94563
import P.M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w299695.w061498
open Finset Matrix w920401 w920401.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (w523590 ι)} {D D' : ℕ} {f f' : w929030 ι}

theorem w729416 (D : ℕ) (z : ℂ) : w476770 L D fun _ => z := ⟨w320738 _, w320738 _⟩
theorem w255966 {u : w523590 ι} (h : u ∈ W L ^ D) : w476770 L D fun x => (u x : ℂ) := ⟨h, w320738 0⟩
theorem w927711 (h : w476770 L D f) (hD : D ≤ D') : w476770 L D' f := ⟨up hD h.1, up hD h.2⟩
theorem w789916 (hL : ∀ u ∈ L, u ∈ L') (h : w476770 L D f) : w476770 L' D f := ⟨v121055 hL h.1, v121055 hL h.2⟩
theorem w250940 (h : w476770 L D f) (h' : w476770 L D f') : w476770 L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem w480778 (h : w476770 L D f) : w476770 L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem w954601 (h : w476770 L D f) (h' : w476770 L D' f') : w476770 L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.v681293 h.1 h'.1) (A.v681293 h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.v681293 h.1 h'.2) (A.v681293 h.2 h'.1))⟩
theorem w936598 (z : ℂ) (h : w476770 L D f) : w476770 L D fun x => z * f x := w927711 (w954601 (w729416 0 z) h) (zero_add D).le

theorem w128497 {κ : Type} (s : Finset κ) {F : κ → w929030 ι} (h : ∀ i, w476770 L D (F i)) : w476770 L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact w729416 D 0
  | cons a s _ ih => simp only [sum_cons]; exact w250940 (h a) ih

theorem w989117 {κ : Type} (s : Finset κ) {F : κ → w929030 ι} (h : ∀ i, w476770 L D (F i)) :
    w476770 L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact w729416 _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact w927711 (w954601 (h a) ih) (by rw [add_one_mul, add_comm])

theorem w284301 {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, w476770 L D fun x => P x i j) (h' : ∀ i j, w476770 L D' fun x => Q x i j) (i : l) (j : n) :
    w476770 L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact w128497 _ fun k => w954601 (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem w078571 (h : ∀ i j, w476770 L D fun x => P x i j) : w476770 L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact w128497 _ fun σ => w936598 _ (w989117 _ fun i => h _ i)

theorem w709032 (h : ∀ i j, w476770 L D fun x => P x i j) (i j : n) : w476770 L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine w078571 fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact w729416 _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem w770724 {g : ℕ} (p : w279396 g) : w476770 (w129794 g) 3 fun t => v458770 t p :=
  w250940 (w255966 (up (by norm_num) (w885231 (w775191 (.inl p)))))
    (w954601 (w255966 (v121055 (List.subset_append_right _ (w556393 g)) (w566760 p.1.1 p.1.2))) (w729416 0 _))

theorem w277764 {g : ℕ} (p : w279396 g) : w476770 (w129794 g) 7 fun t => Complex.exp (2 * π * Complex.I * v458770 t p) := by
  simp only [v458770, w351761, w142818]
  have a : w476770 (w129794 g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    w250940 (w729416 1 1) (w936598 _ (w255966 ((pow_one (W _)).ge (w169297 _))))
  have w : w476770 (w129794 g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    w255966 (w885231 (w247127 (List.mem_append_right _ (w724766 (fun l (t : w632472 g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : w476770 (w129794 g) 1 fun t => ((Real.exp (-(2 * π) * w281531 p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    w255966 (w247127 (w724766 (fun (p : w279396 g) t => Real.exp (-(2 * π) * w281531 p.1.1 p.1.2 t)) p))
  have q := w954601 (w954601 a a) w
  exact w954601 (w954601 q q) e

variable [Fintype ι]

theorem w151705 (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : w476770 L D f) : ContDiff ℝ ω f := w988772 (w701703 hL h.1) (w701703 hL h.2)

variable [DecidableEq ι]

theorem w080211 (h : w451596 D L) (hD : D ≤ D') : w451596 D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem w347708 (w055909 : w844193) (h : w476770 L D f) (hL : w451596 D' L) : w818587 f ∧ ∀ j, w476770 L (D + D') (w485600 j f) :=
  ((w055909 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem w854623 (adj : w243231) (w055909 : w844193) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : w476770 L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : w451596 D L) (hK : w548221 L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (w476770 L' 1 fun x => (f x)⁻¹) ∧ w451596 (2 + (D + D)) L' ∧ w548221 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, w560602⟩ := (w055909 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := w347708 w055909 h hL
  have w942729 : w818587 fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), w560602 (w080211 hL (by omega)) fun _ => ⟨w942729, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => w942729) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show w485600 j (fun x => (f x)⁻¹) = _ from funext fun x => w091882 ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact w936598 _ (w954601 (w954601 (a3 ()) (a3 ())) (w789916 a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [w729416 _ _, w927711 h hD, w729416 _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end w299695.w061498
