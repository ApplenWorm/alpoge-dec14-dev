module

public import P.M99404
public import P.M53872

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w765066
open Flat (w844658)

variable {A B : Type} [Fintype A] [Fintype B] (F : Flat) {s G : ℝ}

theorem w823017 (a : w930260) : a.ex F G ≤ Real.exp (a.w830936 F / G) := by
  unfold w930260.ex
  split_ifs
  exacts [(Real.exp_pos _).le, le_rfl]

theorem w532988 {V : Type} [Fintype V] [DecidableEq V] (M : Type) [Fintype M] [Nonempty M] (y : V → v297605)
    (hG : 0 < G) {v : ℝ} (w573381 : w844658 y ≤ v) : (w930260.v791575 M y).ex F G ≤ Real.exp (v * Real.log (Fintype.card M) / G) := by
  refine (w823017 F _).trans ?_
  rw [w930260.w383758]
  have := Real.log_natCast_nonneg (Fintype.card M)
  gcongr

theorem w189544 (a : w930260) (c : v297605) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact ((ite_eq_right h).trans (by rw [w930260.w006697 F a h])).trans (ite_eq_right h).symm

theorem w168250 (t u : v879065 A) (z : ∀ v, (v908891 s t u).X v) :
    (v908891 s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  classical
  simp only [v908891, w930260.up, v796793, ite_mul, zero_mul, one_mul]
  exact sum_congr rfl fun ω _ => by convert Fintype.sum_ite_eq ω _

theorem w923363 {t u : v879065 A} (ht : ∀ l x, t.wt l x = 0) (hu : ∀ l x, u.wt l x = 0) (z : ∀ v, (v908891 s t u).X v) :
    (v908891 s t u).v764731 z = t.w579066 + u.w579066 - s * Real.log (Fintype.card A) := by
  have : ∑ v, (v908891 s t u).wt v (z v) = 0 := sum_eq_zero fun v _ => by
    rcases v with l | l
    exacts [ht l _, hu l _]
  rw [w930260.v764731, this, zero_add]
  rfl

open Classical in
def w536946 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) : v879065 M where
  L := Option Q
  X _ := M
  T ω z := if z = fun _ => ω then 1 else 0
  d o := o.elim 0 fun p => !₂[q p, 0]
  wt _ _ := 0
  w579066 := c

theorem w749246 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → ℝ) (c : ℝ) :
    w725573 (w536946 M q c) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right h
  wt _ _ := rfl

private theorem w709365 {M Q Q' : Type} [Fintype M] [Fintype Q] [Fintype Q'] (q : Q → ℝ) (q' : Q' → ℝ)
    (c c' : ℝ) : (v908891 s (w536946 M q c) (w536946 M q' c')).w671985
      ((w930260.v791575 M (v908891 s (w536946 M q c) (w536946 M q' c')).y).up (c + c' - s * Real.log (Fintype.card M))) := by
  classical
  refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
    fun z _ => ?_
  · rw [prod_const_one, one_mul, w168250]
    refine (Fintype.sum_eq_single (α := M) (z (.inl none)) fun ω hω => ?_).trans ?_
    · exact mul_eq_zero_of_left ((w749246 M q c).zero ω _ fun H => hω (congrFun H none).symm) _
    by_cases H : (fun l => z (.inl l)) = (fun _ => z (.inl none) : Option Q → M) ∧
        (fun l => z (.inr l)) = (fun _ => z (.inl none) : Option Q' → M)
    · have all : ∀ u, (Sum.rec (fun _ => id) (fun _ => id) u : (v908891 s (w536946 M q c) (w536946 M q' c')).X u → M) (z u) =
          z (.inl none) := by
        rintro (l | l)
        exacts [congrFun H.1 l, congrFun H.2 l]
      exact ((congrArg₂ (· * ·) (ite_eq_left H.1) (ite_eq_left H.2)).trans (mul_one 1)).trans
        (ite_eq_left fun u v => (all u).trans (all v).symm).symm
    · refine (mul_eq_zero.2 ((not_and_or.1 H).imp ((w749246 M q c).zero _ _) ((w749246 M q' c').zero _ _))).trans
        (ite_eq_right fun H' => H ?_).symm
      exact ⟨funext fun l => H' (.inl l) (.inl none), funext fun l => H' (.inr l) (.inl none)⟩
  · rw [w923363 (fun _ _ => rfl) fun _ _ => rfl]
    exact le_of_eq (by simp [w930260.v764731, w930260.up, w930260.v791575, w536946])

private theorem w073768 {a α : ℝ} (h : a ∈ Set.Icc 0 α) (y : ℝ) :
    (!₂[a, y] : v297605) ∈ segment ℝ !₂[0, y] !₂[α, y] := by
  rcases (h.1.trans h.2).eq_or_lt with rfl | hα
  · rw [le_antisymm h.2 h.1]
    exact left_mem_segment _ _ _
  · refine ⟨1 - a / α, a / α, sub_nonneg.2 ((div_le_one hα).2 h.2), div_nonneg h.1 hα.le, by ring, ?_⟩
    ext i
    fin_cases i
    · simp [hα.ne']
    · simp; ring

theorem w253568 {M Q Q' : Type} [Fintype M] [Nonempty M] [Fintype Q] [Fintype Q'] {q : Q → ℝ} {q' : Q' → ℝ}
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hq : ∀ p, q p ∈ Set.Icc 0 γ) (hq' : ∀ p, q' p ∈ Set.Icc 0 α) (hs : 0 < s)
    (hG : 0 < G) :
    (v908891 s (w536946 M q (-(γ / 2 * Real.log (Fintype.card M)))) (w536946 M q' (-(α / 2 * Real.log (Fintype.card M))))).ex
      F G ≤ Real.exp ((α - γ) ^ 2 / (4 * s) * Real.log (Fintype.card M) / G) := by
  refine (w930260.w671985.w222813 F (w709365 q q' _ _) hG).trans ?_
  set P : Fin 4 → v297605 := ![!₂[0, 0], !₂[α, 0], !₂[0, s], !₂[γ, s]] with hP
  have top : ∀ a ∈ Set.Icc 0 γ, (!₂[a, s] : v297605) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 2) (Set.mem_range_self 3) (w073768 ha s)
  have low : ∀ a ∈ Set.Icc 0 α, (!₂[a, 0] : v297605) ∈ convexHull ℝ (Set.range P) := fun a ha =>
    segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1) (w073768 ha 0)
  have hV : w844658 P ≤ s + (α + γ) / 2 + (α - γ) ^ 2 / (4 * s) := by
    rw [hP, w620537 hα hγ hs.le]
    have h₁ := (w172147 (x := 0 - 0) hs).2
    have h₂ := (w172147 (x := α - γ) hs).2
    have h₃ : (α - γ) ^ 2 / (2 * s) = 2 * ((α - γ) ^ 2 / (4 * s)) := by field_simp; ring
    have h₄ : ((0 : ℝ) - 0) ^ 2 / (2 * s) = 0 := by simp
    linarith
  rw [w930260.w079485]
  refine (mul_le_mul_of_nonneg_left (w532988 F M _ hG ((w451163 _ P ?_).trans hV))
    (Real.exp_pos _).le).trans_eq ?_
  · rintro ((_ | p) | (_ | p))
    · convert top 0 ⟨le_rfl, hγ⟩ using 1
      exact zero_add _
    · convert top _ (hq p) using 1
      ext i
      fin_cases i <;> simp [v908891, v796793, w930260.up, w536946]
    · convert low 0 ⟨le_rfl, hα⟩ using 1
      ext i
      fin_cases i <;> simp [v908891, v796793, w930260.up, w536946]
    · exact low _ (hq' p)
  · rw [← Real.exp_add]
    congr 1
    ring

open Classical in
def w861289 (M : Type) [Fintype M] {Q : Type} [Fintype Q] (q : Q → v297605) (c : ℝ) : v879065 Unit where
  L := Option Q
  X _ := M
  T _ z := if ∀ u v, z u = z v then 1 else 0
  d o := o.elim 0 q
  wt _ _ := 0
  w579066 := c

private theorem w994781 {V : Type} [Fintype V] (y : V → v297605) (c : v297605) {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, ‖y v‖ ≤ R) :
    w844658 (fun v => y v + c) ≤ Real.pi * R := by
  have := w013001 y (fun _ => 0) hR fun v => by simpa using h v
  rwa [w848425, zero_add, ← w918952 y c] at this

theorem w036257 {M Q : Type} [Fintype M] [Fintype Q] {q : Q → v297605} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (c : ℝ) (l) : ‖(w861289 M q c).d l‖ ≤ R := by
  rcases l with _ | p
  exacts [norm_zero.trans_le hR, hq p]

theorem w969317 {M Q : Type} [Fintype M] [Nonempty M] [Fintype Q] {q : Q → v297605} {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R) (c : ℝ) (hG : 0 < G) : (v908891 s (w861289 M q c) (w861289 M q c)).ex F G ≤
      Real.exp ((2 * c + 2 * Real.pi * R * Real.log (Fintype.card M)) / G) := by
  have h : (v908891 s (w861289 M q c) (w861289 M q c)).w671985
      (((w930260.v791575 M fun l => (w861289 M q c).d l + !₂[0, s]).mul
        (w930260.v791575 M fun l => (w861289 M q c).d l + 0)).up (2 * c)) := by
    refine w930260.w671985.w071958 id ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
    · rintro (l | l)
      exacts [rfl, add_zero _]
    · rw [prod_const_one, one_mul, w168250, Fintype.sum_unique]
      rfl
    · rw [w923363 (fun _ _ => rfl) fun _ _ => rfl]
      refine le_of_eq ?_
      rw [w930260.v764731, sum_eq_zero (by rintro (l | l) - <;> rfl)]
      simp [w930260.up, w930260.v791575, w930260.mul, w861289, two_mul]
  refine (w930260.w671985.w222813 F h hG).trans ?_
  rw [w930260.w079485, w930260.w354129]
  have h₁ := fun c' => w532988 F M _ hG (w994781 _ c' hR (w036257 (M := M) hR hq c))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h₁ _) (h₁ _) (w930260.w068577 _ _ _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem w186950 (e : B ≃ A) (t u : v879065 A) :
    (v908891 s (t.v663963 e) (u.v663963 e)).ex F G = (v908891 s t u).ex F G := by
  rw [← w483122, ← w483122, w361295 F e s G (fun _ : Unit => t) fun _ : Unit => u]

private theorem w423287 {q : ℕ} {M : Fin (q + 1) → Type} {e : ∀ i, v879065 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}
    (h : ∀ i, w725573 (e i) (ψ i)) :
    (v879065.v361912 e).w671985 (((e 0).mul (v879065.v361912 fun i : Fin q => e i.succ)).v663963 (Fin.consEquiv M).symm) := by
  refine w597003 (w725573.v361912 h) (((h 0).mul (w725573.v361912 fun i : Fin q => h i.succ)).v663963 _) ?_ ?_
    (Fin.sum_univ_succ fun i => (e i).w579066).le
  · rintro ⟨i, l⟩
    induction i using Fin.cases with
    | zero => exact .inr ⟨.inl l, rfl⟩
    | succ i => exact .inr ⟨.inr ⟨i, l⟩, rfl⟩
  · rintro ⟨i, l⟩ ω ω' H
    induction i using Fin.cases with
    | zero => exact H (.inl l) rfl
    | succ i => exact H (.inr ⟨i, l⟩) rfl

theorem w942891 (hs : 0 ≤ s) (hG : 0 < G) {q : ℕ} {M : Fin q → Type} [∀ i, Fintype (M i)]
    {t u : ∀ i, v879065 (M i)} {ψ : ∀ i, M i → ∀ l, (t i).X l} {ψ' : ∀ i, M i → ∀ l, (u i).X l}
    (ht : ∀ i, w725573 (t i) (ψ i)) (hu : ∀ i, w725573 (u i) (ψ' i)) :
    (v908891 s (v879065.v361912 t) (v879065.v361912 u)).ex F G ≤ ∏ i, (v908891 s (t i) (u i)).ex F G := by
  induction q with
  | zero =>
    have h : ∀ {e : ∀ i, v879065 (M i)} {ψ : ∀ i, M i → ∀ l, (e i).X l}, (∀ i, w725573 (e i) (ψ i)) →
        (v879065.v361912 e).w671985 (v879065.v425603 _) := fun h =>
      w597003 (w725573.v361912 h) (w725573.v425603 _) (fun l => l.1.elim0) (fun l => l.1.elim0)
        (by simp [v879065.v361912, v879065.v425603])
    refine (w930260.w671985.w222813 F (w264072 (h ht) (h hu)) hG).trans_eq ?_
    have : Nonempty (∀ i, M i) := ⟨fun i => i.elim0⟩
    rw [w465424 F hs, Fin.prod_univ_zero]
  | succ q ih =>
    refine (w930260.w671985.w222813 F (w264072 (w423287 ht) (w423287 hu)) hG).trans ?_
    rw [w186950, w462091, Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left (ih (fun i => ht i.succ) fun i => hu i.succ) (w930260.w068577 _ _ _)

end w357961.v174784.w765066
