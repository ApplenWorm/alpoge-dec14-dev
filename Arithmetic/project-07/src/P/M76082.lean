import P.M60960

noncomputable section
namespace w439130.v648205.w540248
open MvPolynomial w439130.v648205.w626428 w439130.v648205.w519749

namespace w782721

def v957874 {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem w678537 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (v957874 a b c d 0) = a * x 0 + b * x 1 := by
  simp [v957874]

@[simp] theorem w781224 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (v957874 a b c d 1) = c * x 0 + d * x 1 := by
  simp [v957874]

theorem w363425 {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem w609056 {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (v957874 a' b' c' d')).comp (aeval (v957874 a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, w363425, w678537,
      w781224, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem w475841 {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem w620090 {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (v957874 a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (w475841 _ _) (w475841 _ _))

theorem w302445 {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem w256461 (p : w558414) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem w414641 {R : Type*} [CommRing R] (p : w558414) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (w256461 p)
  push_cast at h
  exact h

def w029842 (p : w558414) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem w827616 (p : w558414) (w : ℤ × ℤ) :
    p.a * (w029842 p w).1 + p.b * (w029842 p w).2 = w.1 ∧ p.c * (w029842 p w).1 + p.d * (w029842 p w).2 = w.2 :=
  ⟨by simp only [w029842]; linear_combination w.1 * w256461 p,
    by simp only [w029842]; linear_combination w.2 * w256461 p⟩

theorem w413918 (p : w558414) : Function.Injective (w029842 p) := fun w w' h => by
  have h1 := w827616 p w
  have h2 := w827616 p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem w220955 {p : w558414} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ w165602 p.α) :
    (((w029842 p w).1 : ℚ), ((w029842 p w).2 : ℚ)) ∈ p.set := by
  have h := w827616 p w
  have e1 : (p.a : ℚ) * ((w029842 p w).1 : ℚ) + p.b * ((w029842 p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((w029842 p w).1 : ℚ) + p.d * ((w029842 p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ w165602 p.α
  rw [e1, e2]
  exact hw

def w745817 (p : w558414) : Fin 2 → w260135 := v957874 (p.a : ℚ) p.b p.c p.d

def w127128 (p : w558414) : Fin 2 → w260135 :=
  v957874 (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem v970565 (p : w558414) : (aeval (w127128 p)).comp (aeval (w745817 p)) = AlgHom.id ℚ w260135 :=
  w609056 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * w414641 (R := ℚ) p,
      by linear_combination y * w414641 (R := ℚ) p⟩

theorem w208139 (p : w558414) : (aeval (w745817 p)).comp (aeval (w127128 p)) = AlgHom.id ℚ w260135 :=
  w609056 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * w414641 (R := ℚ) p,
      by linear_combination y * w414641 (R := ℚ) p⟩

def subst (p : w558414) : w260135 ≃ₐ[ℚ] w260135 :=
  AlgEquiv.ofAlgHom (aeval (w127128 p)) (aeval (w745817 p)) (v970565 p) (w208139 p)

theorem w993463 (p : w558414) (z : ℚ × ℚ) : w284285 (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [w284285, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, w127128, w678537, w781224]
  simp

theorem w068216 (p : w558414) (w : ℤ × ℤ) :
    w284285 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((w029842 p w).1 : ℚ), ((w029842 p w).2 : ℚ)) := by
  rw [w993463]
  refine Prod.ext ?_ ?_ <;> simp only [w029842] <;> push_cast <;> ring

theorem w893196 (p : w558414) (f : w260135) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (w302445 _ (w620090 _ _ _ _) f) ?_
  have h : aeval (w745817 p) (subst p f) = f := AlgHom.congr_fun (w208139 p) f
  calc f.totalDegree = (aeval (w745817 p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := w302445 _ (w620090                     _ _ _ _) _

theorem w046149 (p : w558414) : w284285 (subst p) 0 = 0 := by
  rw [w993463]
  simp

theorem w707824 (p : w558414) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, w284285 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [w993463]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * w414641 (R := ℚ) p
  · linear_combination (z.2 : ℚ) * w414641 (R := ℚ) p

theorem w349510 (p : w558414) : p.set ⊆ w284285 (subst p) '' w165602 p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [w993463]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * w414641 (R := ℚ) p
  · linear_combination z.2 * w414641 (R := ℚ) p

theorem w130024 {q α : ℝ} (hq : 0 < q) (w745568 : q ≤ α) : w165602 q ⊆ w165602 α := by
  rintro z ⟨h0, h1⟩
  have w918091 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right w745568 hx)⟩

theorem w180260 (hR : w470296) (hC : w869498) {g : w260135} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α → 0 ≤ val g z) (hnt : ¬ v820467 g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (w745568 : (q : ℝ) ≤ α) : w731249 g (w165602 q) := by
  have hsub := w130024 (by exact_mod_cast hq) w745568
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem w505063 (hL : w415724) (hR : w470296) (hY : v977017) (hC : w869498)
    {g : w260135} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ w165602 α → 0 ≤ val g z) (hnt : ¬ v820467 g)
    (hd : 3 ≤ g.totalDegree) : w731249 g (w165602 α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, w094685, w423175⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans w094685
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right w094685 hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (w180260 hR hC hinj hnn hnt hd (by exact_mod_cast hq) w423175.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have w918091 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have w694113 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact w180260 hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem w508905 (hL : w415724) (w351038 : v652689) (hR : w470296) (hY : v977017)
    (hC : w869498) {f : w260135} {S : Set (ℚ × ℚ)} (hnt : ¬ v820467 f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : w558414) (hp : p.set ⊆ S) : w731249 f p.set := by
  obtain ⟨w000881, -, -, w223238, -, -, w217862⟩ := w351038 (subst p) f (w165602 p.α) (w046149 p)
  have w107972 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (w029842 p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [w000881, w068216]
  refine (hL f).1 _ _ (w349510 p) (w217862 (w707824 p)
    (w505063 hL hR hY hC p.pos ?_ ?_ (fun h => hnt (w223238 h)) (by rw [w893196]; exact hd)))
  · intro w hw w' hw' h
    rw [w107972, w107972] at h
    exact w413918 p (hinj (hp (w220955 hw)) (hp (w220955 hw')) h)
  · intro w hw
    rw [w107972]
    exact hnn _ (hp (w220955 hw))

end w782721

open w782721 in
theorem w517780 : w907936 := by
  intro hL w351038 hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, w572634⟩ := hS
  have hnt : ¬ v820467 f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List w558414, (∀ p ∈ Q, p.set ⊆ S) → w731249 f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (w508905 hL w351038 hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (w572634 z).1 hz) (hU P fun p hp z hz => (w572634 z).2 ⟨p, hp, hz⟩)

end w439130.v648205.w540248
