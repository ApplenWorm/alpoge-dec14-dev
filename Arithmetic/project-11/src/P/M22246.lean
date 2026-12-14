import P.M75506
import P.M28137
import P.M44118
import Q.M31110

noncomputable section
namespace w403962.w926509
open w357961 w357961.w560388.w846893 MvPolynomial

section w295227
variable {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
  {f : WittVector p (v129527 K dep)}

omit [Fact p.Prime] in
theorem w957474 (v : v973332 dep) :
    v957260 p 1 (Finsupp.single v 1) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 := by
  rw [v957260, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, w269440]

theorem w829390 {t : ℝ} (ht : t ≤ 0) : (1 : v129527 K dep) ∈ w295227 p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [w910113]
  intro a ha
  have h0 : a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, if_neg (Ne.symm h)])
  subst h0
  simpa [v957260] using ht

theorem w152936 {t : ℝ} (ht : t ≤ 0) (Q : v129527 K dep) : Q ∈ w295227 p K dep n f t := by
  simpa using (w295227 p K dep n f t).mul_mem_left Q (w829390 ht)

theorem w492570 {s t : ℝ} (h : s ≤ t) : w295227 p K dep n f t ≤ w295227 p K dep n f s := by
  unfold w295227
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [w910113] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)

theorem w962240 (s t : ℝ) :
    w295227 p K dep n f s * w295227 p K dep n f t ≤ w295227 p K dep n f (s + t) := by
  unfold w295227
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, w262550 hA hB, by simp⟩

theorem w396972 {j : ℕ} (hj : j < n) :
    f.coeff j ∈ w295227 p K dep n f ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩ : v973332 (fun _ : Unit => n)) : v129527 K (fun _ : Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact w695311 _ _⟩)
  rw [w910113]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (w957474 (p := p) (dep := fun _ : Unit => n)
      (⟨((), j), hj⟩ : v973332 (fun _ : Unit => n))).ge

variable (p K dep n f) in
def w034261 (t : ℝ) : AddSubgroup (v129527 (v129527 K dep) dep) where
  carrier := {G | ∀ J : v174850 dep, G.coeff J ∈ w295227 p K dep n f (t - v957260 p 1 J)}
  zero_mem' := by
    intro J
    rw [show (0 : v129527 (v129527 K dep) dep).coeff J = 0 from map_zero (lcoeff (v129527 K dep) J)]
    exact zero_mem _
  add_mem' := by
    intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (v129527 K dep) J) G H]
    exact add_mem (hG J) (hH J)
  neg_mem' := by
    intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (v129527 K dep) J) G]
    exact neg_mem (hG J)

theorem w506549 {t : ℝ} {G : v129527 (v129527 K dep) dep} :
    G ∈ w034261 p K dep n f t ↔ ∀ J : v174850 dep, G.coeff J ∈ w295227 p K dep n f (t - v957260 p 1 J) :=
        Iff.rfl

theorem w539635 {t : ℝ} (ht : t ≤ 0)
    (G : v129527 (v129527 K dep) dep) : G ∈ w034261 p K dep n f t :=
  w506549.2 fun J => w152936
    (by linarith [w073840 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) J]) _

theorem w618185 {s t : ℝ} (h : s ≤ t) : w034261 p K dep n f t ≤ w034261 p K dep n f s :=
  fun _ hG => w506549.2 fun J => w492570 (by linarith) (w506549.1 hG J)

theorem w663720 {s t : ℝ} {G H : v129527 (v129527 K dep) dep} (hG : G ∈ w034261 p K dep n f s)
    (hH : H ∈ w034261 p K dep n f t) : G * H ∈ w034261 p K dep n f (s + t) := by
  classical
  rw [w506549]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have w513829 : x.1 + x.2 = J := by simpa using hx
  have hd : s + t - v957260 p 1 J = (s - v957260 p 1 x.1) + (t - v957260 p 1 x.2) := by
    rw [← w513829, w763942]
    ring
  rw [hd]
  exact w962240 _ _ (Ideal.mul_mem_mul (w506549.1 hG x.1) (w506549.1 hH x.2))

theorem w824025 {t : ℝ} {G : v129527 (v129527 K dep) dep} (hG : G ∈ w034261 p K dep n f t) (k : ℕ) :
    G ^ k ∈ w034261 p K dep n f (k * t) := by
  induction k with
  | zero => exact w539635 (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := w663720 ih hG
    rwa [show ((k + 1 : ℕ) : ℝ) * t = k * t + t by push_cast; ring]

theorem w347173 {σ : Type} (s : Finset σ) (g : σ → v129527 (v129527 K dep) dep) (t : σ → ℝ)
    (h : ∀ i ∈ s, g i ∈ w034261 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ w034261 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w539635 (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w663720 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end w295227

section linear
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {α β : WittVector p (w080701.w702044 p)}

variable (p n α β) in
def w739323 : w548559.w560912 (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)) where
  F x := w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) (-(x : ℝ) * p / (p : ℝ) ^ n)
  one := w539635 (by simp) _
  mul := by
    intro x y a b ha hb
    have h := w663720 ha hb
    have e : -((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n = -(x : ℝ) * p / (p : ℝ) ^ n + -(y : ℝ) * p /
        (p : ℝ) ^ n := by
      push_cast
      ring
    change a * b ∈ w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β)
        (-((x + y : ℤ) : ℝ) * p / (p : ℝ) ^ n)
    rw [e]
    exact h

theorem w227786 (j : ℕ) : (w739323 p n α β).F (-1 * (p : ℤ) ^ j) =
    w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  change w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β)
      (-((-1 * (p : ℤ) ^ j : ℤ) : ℝ) * p / (p : ℝ) ^ n) = _
  congr 1
  push_cast
  ring

theorem w376441 (m : ℕ) (a : WittVector p (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) :
    w548559.w265716 (w739323 p n α β) 0 m a :=
  fun _ _ => w539635 (by simp) _

theorem w552036 (m : ℕ) (l : Fin 2) :
    w548559.w265716 (w739323 p n α β) (-1) m (w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) l) := by
  intro j _
  rw [w227786]
  by_cases hj : j < n
  · have hc : (w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) l).coeff j =
        (X (⟨(l, j), hj⟩ : v973332 (w635352 n)) : v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)) := by
      simp [w317477, w635352, hj]
    rw [hc, w506549]
    intro J
    erw [coeff_X']
    split_ifs with w513829
    · subst w513829
      exact w829390 (sub_nonpos.2
        (w957474 (p := p) (dep := w635352 n) (⟨(l, j), hj⟩ : v973332 (w635352 n))).ge)
    · exact zero_mem _
  · have hc : (w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) l).coeff j = 0 := by
      simp [w317477, w635352, hj]
    rw [hc]
    exact zero_mem _

theorem w054002 {m : ℕ} (hm : m < n) :
    w548559.w265716 (w739323 p n α β) (-1) m
      (WittVector.map (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
        (w545600 p n α β)) := by
  intro j hj
  rw [w227786, WittVector.map_coeff, w506549]
  intro J
  rw [coeff_C]
  split_ifs with w513829
  · subst w513829
    rw [show v957260 p 1 (0 : v174850 (w635352 n)) = 0 by simp [v957260], sub_zero]
    exact w396972 (hj.trans_lt hm)
  · exact zero_mem _

theorem w796316 {j : ℕ} (hj : j < n) :
    w073250 p (w635352 n) (w080701.w702044 p) ((w545600 p n α β).coeff j) ∈
      w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have hα : ∀ γ : WittVector p (w080701.w702044 p),
      WittVector.map (w073250 p (w635352 n) (w080701.w702044 p) :
        v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
        (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) γ) =
      WittVector.map (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα' : ∀ γ : WittVector p (w080701.w702044 p),
      WittVector.map (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
        (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) (w635352 n))) γ) =
      WittVector.map (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht : ∀ l : Fin 2, WittVector.truncate n
      (WittVector.map (w073250 p (w635352 n) (w080701.w702044 p) :
        v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
        (w317477 p (w635352 n) (w080701.w702044 p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
          (w317477 p (w635352 n) (w080701.w702044 p) l) + w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) l) :=
    fun l => w920867 (K := w080701.w702044 p) (dep := w635352 n)
      (w300491.map (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
        (w317477 p (w635352 n) (w080701.w702044 p)) + w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n))) l
  have key : WittVector.truncate n
      (WittVector.map (w073250 p (w635352 n) (w080701.w702044 p) :
        v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)) (w545600 p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
          (w545600 p n α β) +
        (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) α *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 0 +
          WittVector.map
              (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) β *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 1)) := by
    simp only [w545600, map_add, map_mul, hα, hα', ht]
    ring
  have hc : w073250 p (w635352 n) (w080701.w702044 p) ((w545600 p n α β).coeff j) =
      (WittVector.map (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
          (w545600 p n α β) +
        (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) α *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 0 +
          WittVector.map
              (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) β *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI : w548559.w265716 (w739323 p n α β) (-1) j
      (WittVector.map (C : v129527 (w080701.w702044 p) (w635352 n) →+* v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))
          (w545600 p n α β) +
        (WittVector.map (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) α *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 0 +
          WittVector.map
              (algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n))) β *
            w317477 p (w635352 n) (v129527 (w080701.w702044 p) (w635352 n)) 1)) :=
    (w054002 hj).add ((((w376441 j _).mul (w552036 j 0)).add
      ((w376441 j _).mul (w552036 j 1))).v712382 (by norm_num))
  have h := hI j le_rfl
  rw [w227786] at h
  rw [hc]
  exact h

theorem w852644 {ν : ℝ} {A : v129527 (w080701.w702044 p) (fun _ : Unit => n)}
    (hA : A ∈ w360719 p (fun _ : Unit => n) (w080701.w702044 p) 1 ν) :
    w073250 p (w635352 n) (w080701.w702044 p)
            (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w545600 p n α β) A) ∈
      w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν := by
  rw [w910113] at hA
  have w295639 : ∀ a ∈ A.support, w073250 p (w635352 n) (w080701.w702044 p)
      (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w545600 p n α β) (monomial a (A.coeff a))) ∈
        w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν := by
    intro a ha
    have w728137 := w347173 (p := p) (K := w080701.w702044 p) (dep := w635352 n) (n := n)
      (f := w545600 p n α β) a.support
      (fun v => w073250 p (w635352 n) (w080701.w702044 p) ((w545600 p n α β).coeff v.1.2) ^ a v)
      (fun v => (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n))
      (fun v _ => w824025 (w796316 v.2) _)
    have w795580 : v957260 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n) := by
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, w269440]
    have heq : w073250 p (w635352 n) (w080701.w702044 p)
        (ev (w080701.w702044 p) (fun _ : Unit => n) (fun _ => w545600 p n α β) (monomial a (A.coeff a))) =
        algebraMap (w080701.w702044 p) (v129527 (v129527 (w080701.w702044 p) (w635352 n)) (w635352 n)) (A.coeff a) *
          ∏ v ∈ a.support, w073250 p (w635352 n) (w080701.w702044 p) ((w545600 p n α β).coeff v.1.2) ^ a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine w618185 ?_ (w663720 (w539635 (t := 0) le_rfl _) w728137)
    rw [zero_add, ← w795580]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ w295639
end linear

theorem w293164 : w159281 := by
  intro p _ n α β Q ν c I hQ hI
  have hcop : w073250 p (w635352 n) (w080701.w702044 p) Q ∈
      w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν := by
    unfold w295227 at hQ
    refine Submodule.span_induction
      (p := fun x _ => w073250 p (w635352 n) (w080701.w702044 p) x ∈
        w034261 p (w080701.w702044 p) (w635352 n) n (w545600 p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact w852644 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := w663720
          (w539635 (t := 0) le_rfl (w073250 p (w635352 n) (w080701.w702044 p) r)) hx
      rwa [zero_add] at h
  rw [w258541]
  exact w492570 (by linarith) (w506549.1 hcop I)

end w403962.w926509

end
