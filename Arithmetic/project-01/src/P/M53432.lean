import P.M34828

set_option autoImplicit false
noncomputable section
namespace w803620.w180686
open MvPolynomial hiding funext
open w056723.w437932 (w430761 w488775 w346320 w675701)
variable {k ι σ κ F : Type} [Field k]

section
variable [CommRing F] [Algebra k F] (y : σ → F)
def w123946 (t : F) : Prop := ∃ P : MvPolynomial (Option σ) k, P ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) P = 0

theorem opt (t : F) (P : MvPolynomial (Option σ) k) :
    (optionEquivLeft k σ P).eval₂ (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom t = aeval (fun o : Option σ => o.elim t y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, Polynomial.eval₂_mul, hp] <;> simp

theorem v957874 [Fintype ι] (t : ι → F) (a : ι → σ) (h : ∀ i, w123946 (k := k) y (t i)) : w123946 (k := k) y (∑ i, y (a i) * t i) := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨p, p0, hp⟩ : ∑ i, y (a i) * t i ∈ Subalgebra.algebraicClosure (MvPolynomial σ k) F := sum_mem fun i _ => mul_mem
    (aeval_X (R := k) y (a i) ▸ Subalgebra.algebraMap_mem _ (X (a i)))
    ((h i).elim fun P hP => ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 hP.1, (opt y _ P).trans hP.2⟩)
  obtain ⟨P, rfl⟩ := (optionEquivLeft k σ).surjective p
  exact ⟨P, fun e => p0 (e ▸ map_zero _), (opt y _ P).symm.trans hp⟩

theorem w225675 [IsDomain F] {t : F} (h : w123946 (k := k) y t) (S : MvPolynomial (Option σ) k) (hS : aeval (fun o : Option σ => o.elim t y) S ≠ 0) :
    ∃ c : MvPolynomial σ k, c ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) S ∣ aeval y c := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨P, p0, hp⟩ := h
  have : IsAlgebraic (MvPolynomial σ k) (aeval (fun o : Option σ => o.elim t y) S) := by
    rw [← opt]
    exact Algebra.adjoin_le (S := Subalgebra.algebraicClosure (MvPolynomial σ k) F) (Set.singleton_subset_iff.2
      ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 p0, (opt y _ P).trans hp⟩) (Polynomial.aeval_mem_adjoin_singleton _ t)
  exact this.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hS)
end

theorem v163401 {R S : MvPolynomial (Option σ) k} (hR : Prime R) (h : ¬ R ∣ S) : ∃ c : MvPolynomial σ k, c ≠ 0 ∧ ∃ a b, rename some c = a * R + S * b := by
  have := (Ideal.span_singleton_prime hR.ne_zero).2 hR
  let π := Ideal.Quotient.mkₐ k (Ideal.span {R})
  have e : aeval (fun o : Option σ => o.elim (π (X none)) fun j => π (X (some j))) = π := algHom_ext fun o => by cases o <;> exact aeval_X _ _
  obtain ⟨c, c0, b, hb⟩ := w225675 (fun j => π (X (some j))) (t := π (X none)) ⟨R, hR.ne_zero, by
    rw [e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self R)⟩ S (by
    rw [e]; exact fun a => h (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 a)))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  have e' : aeval (fun j => π (X (some j))) c = π (rename some c) := by
    conv_rhs => rw [← e, aeval_rename]
    rfl
  rw [e, e', ← map_mul] at hb
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hb)
  exact ⟨c, c0, a, b, by rw [ha, sub_add_cancel]⟩

theorem v957260 (f : σ → MvPolynomial κ k) {e : ℕ} (h : ∀ i, (f i).totalDegree ≤ e) (P : MvPolynomial σ k) :
    (aeval f P).totalDegree ≤ P.totalDegree * e := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)

theorem ev (f : σ → MvPolynomial κ k) (x : κ → k) (P : MvPolynomial σ k) : eval x (aeval f P) = eval (fun i => eval x (f i)) P :=
  comp_aeval_apply f (aeval x) P

theorem v585129 {a : MvPolynomial σ k} (h0 : a ≠ 0) (h : ¬ IsUnit a) : 0 < a.totalDegree := Nat.pos_of_ne_zero fun e => by
  rw [totalDegree_eq_zero_iff_eq_C] at e
  rw [e] at h h0
  exact h ((Ne.isUnit fun z => h0 (by rw [z, C_0])).map C)

theorem w107538 (i : σ) (a : MvPolynomial σ k) : (pderiv i a).totalDegree ≤ a.totalDegree - 1 := Finset.sup_le fun m hm => by
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv a m).symm.trans_ne (mem_support_iff.1 hm))))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  exact Nat.le_sub_one_of_lt this

theorem v456095 [CharZero k] {R : MvPolynomial (Option σ) k} (h : pderiv none R = 0) : ∃ c, rename some c = R := by
  refine exists_rename_eq_of_vars_subset_range R _ (Option.some_injective σ) ?_
  rintro (_ | j) hj
  · obtain ⟨d, hd, h0⟩ := (mem_vars_iff_mem_support _).1 hj
    obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h0)))
    have := coeff_pderiv (i := none) R m
    rw [h] at this
    exact absurd this.symm (mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_add_one_ne_zero _))
  · exact ⟨j, rfl⟩

def w873598 (δ : ℕ) (Z : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ δ → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) → x ∈ Z
def w161820 (B : ℕ) (Z : Set (ι → k)) : Prop := ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = Z ∧ ∀ W ∈ 𝒵, w346320 W ∧ w873598 B W

section
variable {Z W : Set (ι → k)} {B B' : ℕ}
theorem w873598.mono (h : w873598 B Z) (l : B ≤ B') : w873598 B' Z := fun x hx => h x fun A hA => hx A (hA.trans l)
theorem w161820.mono (h : w161820 B Z) (l : B ≤ B') : w161820 B' Z := h.imp fun _ a => ⟨a.1.trans (Nat.cast_le.2 l), a.2.1, fun W hW => (a.2.2 W hW).imp_right (·.mono l)⟩
theorem w161820.v509967 (h : ∀ x, x ∉ Z) : w161820 B Z := ⟨∅, by simp, Set.sUnion_empty.trans (Set.eq_empty_of_forall_notMem h).symm, fun _ a => a.elim⟩
theorem w161820.v005054 (h : w161820 B Z) (h' : w161820 B' W) : w161820 (B + B') (Z ∪ W) := by
  obtain ⟨a, a1, a2, a3⟩ := h
  obtain ⟨b, w747348, w583709, w462446⟩ := h'
  exact ⟨a ∪ b, (Set.encard_union_le _ _).trans (Nat.cast_add (R := ℕ∞) B B' ▸ add_le_add a1 w747348), by rw [Set.sUnion_union, a2, w583709], fun V hV => hV.elim
    (fun h => (a3 V h).imp_right (·.mono (Nat.le_add_right _ _))) fun h => (w462446 V h).imp_right (·.mono (Nat.le_add_left _ _))⟩
end

variable [Fintype ι]
theorem w373349 [IsAlgClosed k] [Fintype σ] [Fintype κ] (w375114 : w675701) (D : ℕ) : ∃ c, ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
    w873598 D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → w488775 c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)} := by
  obtain ⟨c, hc⟩ := w375114 k ((ι ⊕ σ) ⊕ κ) κ (D + 1)
  refine ⟨c, fun Z w f w512847 hw hf => ?_⟩
  have := hc ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, w512847 _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] (u : Finset ι)
def gen {A : Type} [CommRing A] (x : ι → A) (s : ι ⊕ ι → A) : Option (ι ⊕ ι) → A
  | none => ∑ i, s (.inr i) * x i
  | some (.inl i) => if i ∈ u then x i else s (.inl i)
  | some (.inr i) => s (.inr i)
theorem w611470 {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (x : ι → A) (s : ι ⊕ ι → A) :
    (fun o => f (gen u x s o)) = gen u (fun i => f (x i)) fun j => f (s j) := by
  funext o
  rcases o with _ | i | i <;> simp [gen, apply_ite f]
theorem w792774 (x : ι → MvPolynomial κ k) (s : ι ⊕ ι → MvPolynomial κ k) (hx : ∀ i, (x i).totalDegree ≤ 1) (hs : ∀ j, (s j).totalDegree ≤ 1) (o) :
    (gen u x s o).totalDegree ≤ 2 := by
  rcases o with _ | i | i
  · exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hs _) (hx _))
  · rw [gen]
    split_ifs
    exacts [(hx _).trans one_le_two, (hs _).trans one_le_two]
  · exact (hs _).trans one_le_two
def w603763 (x : ι → k) : MvPolynomial (Option (ι ⊕ ι)) k →ₐ[k] MvPolynomial (ι ⊕ ι) k := aeval (gen u (fun i => C (x i)) X)
def w153461 (Z : Set (ι → k)) : Prop := ∃ c : MvPolynomial (ι ⊕ ι) k, c ≠ 0 ∧ ∀ x ∈ Z, w603763 u x (rename some c) = 0

theorem w722131 [Infinite k] (x : ι → k) (S : MvPolynomial (Option (ι ⊕ ι)) k) : w603763 u x S = 0 ↔ ∀ s, eval (gen u x s) S = 0 := by
  rw [MvPolynomial.funext_iff]
  simp only [w603763, ev, w611470, eval_C, eval_X, map_zero]

theorem w841166 [Infinite k] {Z : Set (ι → k)} {S : MvPolynomial (Option (ι ⊕ ι)) k} (h : ∀ y ∈ Z, w603763 u y S = 0) {x : ι → k}
    (hx : ∀ A : MvPolynomial ι k, A.totalDegree ≤ S.totalDegree * 2 → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) : w603763 u x S = 0 := by
  refine (w722131 u x S).2 fun s => ?_
  have := hx _ (v957260 _ (w792774 u X (fun j => C (s j)) (fun i => (totalDegree_X i).le) fun j => (totalDegree_C _).le.trans zero_le_one) S)
  simp only [ev, w611470, eval_C, eval_X] at this
  exact this fun y hy => (w722131 u y S).1 (h y hy) s

theorem v113546 (x : ι → k) (i : ι) (P : MvPolynomial (Option (ι ⊕ ι)) k) :
    pderiv (.inr i) (w603763 u x P) = w603763 u x (pderiv (some (.inr i)) P) + C (x i) * w603763 u x (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [w603763]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    have : pderiv (.inr i) (w603763 u x (X o)) = w603763 u x (pderiv (some (.inr i)) (X o)) + C (x i) * w603763 u x (pderiv none (X o)) := by
      rcases o with _ | j | j
      · simp [w603763, gen, Pi.single_apply]
      · by_cases h : j ∈ u <;> simp [w603763, gen, h]
      · by_cases h : j = i <;> simp [w603763, gen, h]
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, this]
    ring

theorem clear (R : MvPolynomial (Option (ι ⊕ ι)) k) (A : MvPolynomial ι k) :
    ∃ (n : ℕ) (S : MvPolynomial (Option (ι ⊕ ι)) k), ∀ x, w603763 u x R = 0 → w603763 u x S = w603763 u x (pderiv none R) ^ n * C (eval x A) := by
  induction A using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x _ => by simp [w603763]⟩
  | add p q hp hq =>
    obtain ⟨n, S, h⟩ := hp
    obtain ⟨m, T, g⟩ := hq
    exact ⟨n + m, pderiv none R ^ m * S + pderiv none R ^ n * T, fun x hx => by simp only [map_add, map_mul, map_pow, h x hx, g x hx]; ring⟩
  | mul_X p i hp =>
    obtain ⟨n, S, h⟩ := hp
    refine ⟨n + 1, S * -pderiv (some (.inr i)) R, fun x hx => ?_⟩
    have := v113546 u x i R
    rw [hx, map_zero] at this
    simp only [map_mul, map_neg, h x hx, eval_X, neg_eq_of_add_eq_zero_right this.symm]
    ring

theorem w403806 {Z : Set (ι → k)} {R : MvPolynomial (Option (ι ⊕ ι)) k} (hR : Prime R) (h : ∀ x ∈ Z, w603763 u x R = 0 ∧ w603763 u x (pderiv none R) ≠ 0)
    (d : ¬ w153461 u Z) : w346320 Z := by
  refine ⟨by_contra fun e => d ⟨1, one_ne_zero, fun x hx => (e ⟨x, hx⟩).elim⟩, fun A B hAB => ?_⟩
  choose n S e using clear u R
  have f : ∀ A, R ∣ S A → ∀ x ∈ Z, eval x A = 0 := fun A ⟨b, hb⟩ x hx => by
    have := e A x (h x hx).1
    rw [hb, map_mul, (h x hx).1, zero_mul] at this
    exact C_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (h x hx).2))
  refine (hR.dvd_or_dvd (by_contra fun c => d ((v163401 hR c).imp fun c ⟨c0, a, b, hc⟩ => ⟨c0, fun x hx => ?_⟩))).imp (f A) (f B)
  rw [hc, map_add, map_mul, map_mul, map_mul, (h x hx).1, e A x (h x hx).1, e B x (h x hx).1, mul_mul_mul_comm, ← C_mul, ← map_mul, hAB x hx]
  simp

theorem rel {Z : Set (ι → k)} (h : ∀ i ∉ u, w153461 (insert i u) Z) : ∃ R, R ≠ 0 ∧ ∀ x ∈ Z, w603763 u x R = 0 := by
  have w156992 : ∀ (v : Option (ι ⊕ ι) → Z → MvPolynomial (ι ⊕ ι) k) (P : MvPolynomial (Option (ι ⊕ ι)) k) x, aeval v P x = aeval (fun o => v o x) P :=
    fun v P x => comp_aeval_apply v (Pi.evalAlgHom k _ x) P
  obtain ⟨R, w575353, hR⟩ := v957874 (k := k) (fun j (x : Z) => gen u (fun i => C (x.1 i)) (X (R := k)) (some j)) (fun i x => C (x.1 i)) .inr fun i => by
    by_cases hi : i ∈ u
    · exact ⟨X none - X (some (.inl i)), sub_ne_zero.2 (X_injective.ne (by simp)), funext fun x => by simp [gen, hi]⟩
    obtain ⟨c, c0, hc⟩ := h i hi
    refine ⟨rename (fun j => if j = .inl i then none else some j) c, (map_ne_zero_iff _ (rename_injective _ fun a b e => by grind)).2 c0, funext fun x => ?_⟩
    rw [w156992, Pi.zero_apply, ← hc x.1 x.2, w603763, aeval_rename, aeval_rename]
    refine congrArg (aeval · c) (funext ?_)
    rintro (j | j)
    · by_cases e : j = i <;> simp [gen, e]
    · simp [gen]
  refine ⟨R, w575353, fun x hx => Eq.trans (congrArg (aeval · R) (funext fun o => ?_)) ((w156992 _ R ⟨x, hx⟩).symm.trans (congrFun hR _))⟩
  cases o
  · simp [gen]
  · rfl

variable [IsAlgClosed k] [CharZero k] (w375114 : w675701)
include w375114
theorem v668078 (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) (H : ∀ δ, ∃ B, ∀ Z, w873598 δ Z → p Z → w153461 u Z → w161820 B Z) (c : ℕ) :
    ∀ δ, ∃ B, ∀ Z R, w873598 δ Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, w603763 u x R = 0) → w161820 B Z := by
  induction c with
  | zero => exact fun _ => ⟨0, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro δ
    obtain ⟨w971503, h1⟩ := ih (δ + c * 2)
    obtain ⟨e, he⟩ := w373349 (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := ι) w375114 (δ + c * 2 + 1)
    obtain ⟨w643057, h2⟩ := H e
    obtain ⟨w858269, h0⟩ := H δ
    refine ⟨w858269 + w971503 + w643057 + e + 1 + w971503, fun Z R w512847 w851574 w575353 hc hR => ?_⟩
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → w161820 w971503 {x ∈ Z | w603763 u x S = 0} := fun S s0 hS => h1 _ S
      (fun x hx => ⟨w512847 x fun A a b => hx A (by omega) fun y hy => b y hy.1, w841166 u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) w851574) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .v509967 fun x hx => (un.map (w603763 u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := v456095 d0
        exact (h0 Z w512847 w851574 ⟨q, fun z => w575353 (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := w107538 none R
      have d2 := v585129 w575353 un
      have w130284 : w873598 e (w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (w512847.mono (by omega)) ((v957260 _ (w792774 u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, w611470, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← w722131] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => w512847 x fun A _ b => hx A fun y hy => b y hy.1
      have g : w161820 (w858269 + w971503 + w643057 + e + 1) (w430761 {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}) := by
        by_cases d : w153461 u {x ∈ Z | w603763 u x (pderiv none R) ≠ 0}
        · exact (h2 _ w130284 (hp _ _ le w851574) (d.imp fun q hq => ⟨hq.1, fun x hx => w841166 u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, w399631⟩ := w403806 u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (w399631 A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            w130284.mono (by omega)⟩
      convert g.v005054 (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul w575353
      have w277002 := right_ne_zero_of_mul w575353
      have d1 := v585129 a0 ha
      have d2 := v585129 w277002 hb
      rw [totalDegree_mul_of_isDomain a0 w277002] at hc
      convert ((sub a a0 (by omega)).v005054 (sub b w277002 (by omega))).mono (show _ ≤ w858269 + w971503 + w643057 + e + 1 + w971503 by omega) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem w542889 (n : ℕ) : ∀ δ, ∃ B, ∀ Z : Set (ι → k), w873598 δ Z → {u | ¬ w153461 u Z}.ncard < n → w161820 B Z := by
  induction n with
  | zero => exact fun _ => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro δ
    obtain ⟨e, he⟩ := w373349 (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := Option (ι ⊕ ι)) w375114 (δ + 2)
    choose B hB using fun u : Finset ι => v668078 u w375114 (fun Z : Set (ι → k) => ({v | ¬ w153461 v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (w573381 : ¬ w153461 v W) (d : w153461 v Z) =>
        w573381 (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h)
      (fun δ => (ih δ).imp fun B h Z a b d => h Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (e + 1) δ
    refine ⟨∑ u, B u, fun Z w512847 hn => ?_⟩
    by_cases d : w153461 ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .v509967 fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [w603763, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, w382937⟩ := Set.exists_max_image {u | ¬ w153461 u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, w575353, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (w382937 _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => w575353 (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) (w512847.mono (by omega)) (by simp) (fun o => (w792774 u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (Nat.le_add_left 2 δ)) z
    simp only [w611470, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A w512847 ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (w722131 u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (w722131 u x R).1 (hR x hx) s

theorem comp (δ : ℕ) : ∃ B, ∀ Z : Set (ι → k), w873598 δ Z → w161820 B Z :=
  (w542889 w375114 ((Set.univ : Set (Finset ι)).ncard + 1) δ).imp fun _ h Z a => h Z a (Nat.lt_succ_of_le (Set.ncard_le_ncard (Set.subset_univ _)))

end w803620.w180686
