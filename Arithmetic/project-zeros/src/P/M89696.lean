module

public import P.M99404
public import P.M53872

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066
open Flat (w844658)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem w532988 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M]
    (y : V → v297605) (hG : 0 < G) {v : ℝ} (w573381 : w844658 y ≤ v) :
    (w930260.v791575 M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  unfold w930260.ex
  split_ifs
  · positivity
  · rw [w930260.w383758 F M y]
    gcongr
    all_goals exact Real.log_natCast_nonneg _

theorem w189544 (a : w930260) (c : v297605) : (a.shift c).ex F G = a.ex F G := by
  unfold w930260.ex
  change (if a.T = 0 then _ else _) = _
  split_ifs with h
  · rfl
  · rw [w930260.w006697 F a h c]

theorem w168250 (t u : v879065 A) (z : ∀ v, (v908891 s t u).X v) :
    (v908891 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp [v908891, v796793, w930260.up, ite_mul, sum_ite_eq]

theorem w923363 {t u : v879065 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0)
    (z : ∀ v, (v908891 s t u).X v) :
    (v908891 s t u).v764731 z = t.w579066 + u.w579066 - s * Real.log (Fintype.card A) := by
  rw [w930260.v764731, sum_eq_zero fun v _ => ?_]
  · simp only [v908891, v796793, w930260.up]; ring
  · rcases v with l | l
    exacts [ht l _, hu l _]

open Classical in
def w536946 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : v879065 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w579066 := c

theorem w749246 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    w725573 (w536946 M q c) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ _ h => if_neg h, fun _ _ => rfl⟩

private theorem w709365 {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ)
    (q' : Q' → ℝ) (c c' : ℝ) : (v908891 s (w536946 M q c) (w536946 M q' c')).w671985
      ((w930260.v791575 M (v908891 s (w536946 M q c) (w536946 M q' c')).y).up
        (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1)
    (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
  · have D := w749246 M q c
    have D' := w749246 M q' c'
    rw [w168250]
    simp only [w930260.up, w930260.v791575, prod_const_one, one_mul]
    split_ifs with hz
    · set w322938 : M := z (.inl none)
      rw [sum_eq_single w322938, show (fun l => z (.inl l)) = fun _ => w322938 from
          funext fun l => hz (.inl l) (.inl none),
        show (fun l => z (.inr l)) = fun _ => w322938 from funext fun l => hz (.inr l) (.inl none),
        D.one, D'.one, one_mul]
      · exact fun ω _ h => by
          rw [D.zero ω (fun l => z (.inl l)) fun e => h (congrFun e none).symm, zero_mul]
      · simp
    · refine sum_eq_zero fun ω _ => ?_
      by_cases h1 : (fun l => z (.inl l)) = fun _ => ω
      · by_cases h2 : (fun l => z (.inr l)) = fun _ => ω
        · exact (hz (by rintro (u | u) (v | v) <;> simp only [id, congrFun h1, congrFun h2])).elim
        · rw [D'.zero ω _ h2, mul_zero]
      · rw [D.zero ω _ h1, zero_mul]
  · rw [w923363 (t := w536946 M q c) (u := w536946 M q' c') (fun _ _ => rfl) (fun _ _ => rfl)]
    simp [w930260.v764731, w930260.up, w930260.v791575]
    exact le_rfl

private theorem w073768 {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : v297605) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  obtain ⟨h0, h1⟩ := h
  rcases eq_or_lt_of_le (h0.trans h1) with hα | hα
  · obtain rfl : a = 0 := le_antisymm (h1.trans hα.symm.le) h0
    exact left_mem_segment ℝ _ _
  · refine ⟨1 - a / α, a / α, by rw [sub_nonneg, div_le_one hα]; exact h1,
      div_nonneg h0 hα.le, by ring, ?_⟩
    ext i
    fin_cases i <;> simp <;> field_simp <;> ring

theorem w253568 {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q']
    {q : Q → ℝ} {q' : Q' → ℝ} {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ)
    (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s) (hG : 0 < G) :
    (v908891 s (w536946 M q (-(γ / 2 * Real.log (Fintype.card M))))
        (w536946 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex F G ≤
      Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  have hV : w844658 (v908891 s (w536946 M q (-(γ / 2 * Real.log (Fintype.card M))))
      (w536946 M q' (-(α / 2 * Real.log (Fintype.card M))))).y ≤
      s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    set P : Fin 4 → v297605 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
    have hS (i j) : segment ℝ (P i) (P j) ⊆ convexHull ℝ (Set.range P) :=
      segment_subset_convexHull ⟨i, rfl⟩ ⟨j, rfl⟩
    refine (w451163 _ P fun v => ?_).trans ?_
    · rcases v with (_ | p) | (_ | p) <;> [convert hS 2 3 (w073768 ⟨le_rfl, hγ⟩ s) using 1;
        convert hS 2 3 (w073768 (hq p) s) using 1;
        convert hS 0 1 (w073768 ⟨le_rfl, hα⟩ 0) using 1;
        exact hS 0 1 (w073768 (hq' p) 0)] <;>
        ext i <;> fin_cases i <;> simp [v908891, v796793, w536946, w930260.up]
    · rw [hP, w620537 hα hγ hs.le]
      have h1 := (w172147 (x := 0 - 0) hs).2
      have h2 := (w172147 (x := α - γ) hs).2
      have h3 : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by
        field_simp; ring
      have h4 : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
      linarith
  refine (w930260.w671985.w222813 F (w709365 q q' _ _) hG).trans ?_
  rw [w930260.w079485]
  refine (mul_le_mul_of_nonneg_left (w532988 F M _ hG hV) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

open Classical in
def w861289 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → v297605) (c : ℝ) : v879065 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w579066 := c

private theorem w994781 {V : Type} [Fintype V] (y : V → v297605) (c : v297605) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ v, ‖y v‖ ≤ R) : w844658 (fun v => y v + c) ≤ Real.pi * R := by
  rw [w918952]
  refine (w013001 y (fun _ => 0) hR fun v => ?_).trans ?_
  · rw [dist_zero_right]; exact h v
  · rw [w848425, zero_add]

theorem w036257 {M Q : Type} [Fintype M] [Fintype Q] {q : Q → v297605} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (l) : ‖(w861289 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  · simpa [w861289] using hR
  · exact hq p

theorem w969317 {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → v297605} {R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) :
    (v908891 s (w861289 M q c) (w861289 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  classical
  have hd := w036257 (M := M) hR hq c
  have h1 : w844658 (fun l => (w861289 M q c).d l + !₂[0, s]) ≤ Real.pi * R := w994781 _ _ hR hd
  have h2 : w844658 (w861289 M q c).d ≤ Real.pi * R := by simpa using w994781 _ 0 hR hd
  have w102701 : (v908891 s (w861289 M q c) (w861289 M q c)).w671985
      (((w930260.v791575 M fun l => (w861289 M q c).d l + !₂[0, s]).mul (w930260.v791575 M (w861289 M q c).d)).up
        (2 * c)) := by
    refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1)
      (fun v => Sum.rec (fun _ => id) (fun _ => id) v) (fun z => ?_) (fun z _ => ?_)
    · rw [w168250, Fintype.sum_unique]
      simp only [prod_const_one, one_mul]
      rfl
    · rw [w923363 (t := w861289 M q c) (u := w861289 M q c) (fun _ _ => rfl) (fun _ _ => rfl), w930260.v764731,
        sum_eq_zero fun v _ => ?_]
      · simp [w861289, w930260.up, w930260.mul, w930260.v791575] <;> linarith
      · rcases v <;> rfl
  refine (w930260.w671985.w222813 F w102701 hG).trans ?_
  rw [w930260.w079485, w930260.w354129]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (w532988 F M _ hG h1) (w532988 F M _ hG h2)
    (w930260.w068577 F G _) (Real.exp_pos _).le) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem w186950 (e : B ≃ A) (t u : v879065 A) :
    (v908891 s (t.v663963 e) (u.v663963 e)).ex F G = (v908891 s t u).ex F G := by
  rw [← w483122 F s G (t.v663963 e) (u.v663963 e), ← w483122 F s G t u]
  exact w361295 F e s G (fun _ => t) (fun _ => u) 1

private theorem w423287 {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, v879065 (M i)}
    {ψ : ∀ i, M i → ∀ l, (e i).X l} (h : ∀ i, w725573 (e i) (ψ i)) :
    (v879065.v361912 e).w671985 (((e 0).mul (v879065.v361912 fun i : Fin q => e i.succ)).v663963
      (Fin.consEquiv M).symm) := by
  refine w597003 (w725573.v361912 h) ((w725573.mul (h 0) (w725573.v361912 fun i => h i.succ)).v663963 _) ?_ ?_
    (Fin.sum_univ_succ _).le
  · rintro ⟨i, l⟩
    right
    revert l
    exact Fin.cases (fun l => ⟨Sum.inl l, rfl⟩) (fun j l => ⟨Sum.inr ⟨j, l⟩, rfl⟩) i
  · rintro ⟨i, l⟩ β β' H
    revert l
    exact Fin.cases (fun l H => H (Sum.inl l) rfl) (fun j l H => H (Sum.inr ⟨j, l⟩) rfl) i

theorem w942891 (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, v879065 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, w725573 (t i) (ψ i)) (hu : ∀ i, w725573 (u i) (ψ' i)) :
    (v908891 s (v879065.v361912 t) (v879065.v361912 u)).ex F G ≤ ∏ i, (v908891 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    haveI : Nonempty (∀ i : Fin 0, M i) := ⟨fun i => i.elim0⟩
    have hp : ∀ {e : ∀ i, v879065 (M i)} {φ : ∀ i, M i → ∀ l, (e i).X l},
        (∀ i, w725573 (e i) (φ i)) → (v879065.v361912 e).w671985 (v879065.v425603 _) := fun h =>
      w597003 (w725573.v361912 h) (w725573.v425603 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [v879065.v361912, v879065.v425603])
    rw [Fin.prod_univ_zero]
    exact (w930260.w671985.w222813 F (w264072 (hp ht) (hp hu)) hG).trans (w465424 F hs G).le
  | succ q ih =>
    rw [Fin.prod_univ_succ]
    refine (w930260.w671985.w222813 F (w264072 (w423287 ht) (w423287 hu)) hG).trans ?_
    rw [w186950 F (Fin.consEquiv M).symm, w462091 F s G]
    exact mul_le_mul_of_nonneg_left (ih (ht := fun i => ht i.succ) (hu := fun i => hu i.succ))
      (w930260.w068577 F G _)

end w357961.v174784.w765066
