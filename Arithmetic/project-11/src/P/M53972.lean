import P.M41817

noncomputable section

namespace w403962.w926509.w634088
open w357961 w357961.w560388.w846893 MvPolynomial

section Ideal
variable {p : ℕ} {S : Type} [CommRing S] {n : ℕ}

def w629505 (p n : ℕ) (a : v174850 (fun _ : Unit => n)) : ℕ :=
  Finsupp.weight (fun v : v973332 (fun _ : Unit => n) => p ^ v.1.2) a

def w059431 (n : ℕ) (f : WittVector p S) (a : v174850 (fun _ : Unit => n)) : S :=
    a.prod fun v e => f.coeff v.1.2 ^ e

def w754994 (n : ℕ) (f : WittVector p S) (w : ℕ) : Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ w629505 p n a ∧ r = w059431 n f a}

theorem w215898 (a b : v174850 (fun _ : Unit => n)) :
    w629505 p n (a + b) = w629505 p n a + w629505 p n b := by
  unfold w629505; exact map_add _ a b

theorem w999492 (v : v973332 (fun _ : Unit => n)) (e : ℕ) :
    w629505 p n (Finsupp.single v e) = e * p ^ v.1.2 := by
  unfold w629505
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]

theorem w390624 (f : WittVector p S) (a b : v174850 (fun _ : Unit => n)) :
    w059431 n f (a + b) = w059431 n f a * w059431 n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem w201518 (f : WittVector p S) : w059431 n f 0 = 1 := Finsupp.prod_zero_index

theorem w101849 (f : WittVector p S) (v : v973332 (fun _ : Unit => n)) (e : ℕ) :
    w059431 n f (Finsupp.single v e) = f.coeff v.1.2 ^ e :=
  Finsupp.prod_single_index (pow_zero _)

theorem w931865 (f : WittVector p S) (x : S) : x ∈ w754994 (p := p) n f 0 := by
  have h1 : (1 : S) ∈ w754994 (p := p) n f 0 :=
      Submodule.subset_span ⟨0, Nat.zero_le _, (w201518 f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1

theorem w619074 (f : WittVector p S) {w w' : ℕ} (h : w ≤ w') :
    w754994 (p := p) n f w' ≤ w754994 n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩

theorem w235800 (f : WittVector p S) {j : ℕ} (hj : j < n) (e : ℕ) :
    f.coeff j ^ e ∈ w754994 (p := p) n f (e * p ^ j) :=
  Submodule.subset_span
      ⟨Finsupp.single ⟨((), j), hj⟩ e, (w999492 (p := p) ⟨((), j), hj⟩ e).ge,
    (w101849 f ⟨((), j), hj⟩ e).symm⟩

theorem w600329 (f : WittVector p S) {w w' : ℕ} {x y : S} (hx : x ∈ w754994 (p := p) n f w)
    (hy : y ∈ w754994 (p := p) n f w') : x * y ∈ w754994 (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ w754994 (p := p) n f (w + w')) ?_ ?_
      ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction
        (p := fun y _ => w059431 n f a * y ∈ w754994 (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [w215898]; omega, (w390624 f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h

theorem w730450 (f : WittVector p S) {w : ℕ} {x : S} (hx : x ∈ w754994 (p := p) n f w)
    (k : ℕ) :
    x ^ k ∈ w754994 (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact w931865 f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact w600329 f ih hx

theorem w548180 {ι : Type} (f : WittVector p S) (s : Finset ι) (g : ι → S) (w : ι → ℕ)
    (h : ∀ i ∈ s, g i ∈ w754994 (p := p) n f (w i)) : ∏ i ∈ s, g i ∈ w754994 (p := p) n f
        (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w931865 (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact w600329 f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [Fact p.Prime]

theorem w110582 (hn : 1 ≤ n) (a : v174850 (fun _ : Unit => n)) :
    v957260 p (1 : Unit → ℝ) a * (p : ℝ) ^ (n - 1) = (w629505 p n a : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold v957260 w629505
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [w269440, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.add_sub_cancel]
  field_simp
  ring

theorem w556140 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} (hn : 1 ≤ n)
    (f : WittVector p (v129527 K dep))
    (t : ℕ) : w295227 p K dep n f t = w754994 n f (t * p ^ (n - 1)) := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have w795580 : ∀ a : v174850 (fun _ : Unit => n), (t : ℝ) ≤ v957260 p 1 a ↔ t * p ^
      (n - 1) ≤ w629505 p n a := by
    intro a
    have h := w110582 (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw' : ((t * p ^ (n - 1) : ℕ) : ℝ) ≤ w629505 p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have w000881 : ∀ a : v174850 (fun _ : Unit => n), ev K (fun _ : Unit => n) (fun _ => f)
      (monomial a 1) = w059431 n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP' : P ∈ Submodule.span K
        ((fun a => monomial a (1 : K)) '' {a | (t : ℝ) ≤ v957260 p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction
        (p := fun P _ => ev K (fun _ : Unit => n) (fun _ => f) P ∈ w754994 n f
      (t * p ^ (n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [w000881]
      exact Submodule.subset_span ⟨a, (w795580 a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t : ℝ) ≤ v957260 p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (w795580 a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, w000881]

end Ideal

section Transfer
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] {n : ℕ}

theorem w252426 (l U : WittVector p S) {j : ℕ} (hj : j < n) :
    U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j ∈ w754994 n (l * U) (p ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF : (l * U).coeff j ∈ w754994 n (l * U) (p ^ j) := by
    simpa using w235800 (l * U) hj 1
  have w800715 : ∀ a ∈ w486204 p j, U.coeff 0 ^ (j * p ^ j) *
      w665342 l U a ((WittVector.wittMul p j).coeff a) ∈ w754994 n (l * U) (p ^ j) := by
    intro a ha
    rw [w486204, Finset.mem_filter] at ha
    have hw := w316031 p ha.1
    have hu : U.coeff 0 ^ (j * p ^ j) = ∏ x ∈ a.support,
        (U.coeff 0 ^ (j * w049290 p 0 x)) ^ a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [w665342, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := w548180 (n := n) (l * U) a.support
      (fun x => (U.coeff 0 ^ (j * w049290 p 0 x)) ^ a x
          * Function.uncurry ![l.coeff, U.coeff] x ^ a x)
      (fun x => a x * w049290 p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine w730450 _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai : a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi : p ^ i ≤ a (0, i) * p ^ i := by
        simpa using Nat.mul_le_mul_right (p ^ i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij : i ≤ j := w463476 p (le_trans hpi (w361328 p ha.1 hai))
      have hij' : i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have w795422 : U.coeff 0 ^ (j * w049290 p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff]
          (0, i) =
          U.coeff 0 ^ ((j - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [w049290]
      rw [w795422, show w049290 p 0 (0, i) = p ^ i by simp [w049290]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact w931865 _ _
  have heq : U.coeff 0 ^ ((j + 1) * p ^ j) * l.coeff j = U.coeff 0 ^ (j * p ^ j) * (l * U).coeff j -
      ∑ a ∈ w486204 p j, U.coeff 0 ^ (j * p ^ j) * w665342 l U a
          ((WittVector.wittMul p j).coeff a) := by
    rw [w529834 l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ w800715)

theorem w154139 (hn : 1 ≤ n) (w : ℕ) :
    ∀ k (a : v174850 (fun _ : Unit => n)), w629505 p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ w629505 p n b ∧ w629505 p n b < w + p ^ (n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt : k < w + p ^ (n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hN : 0 < p ^ (n - 1) := pow_pos hp _
  have ha : a ≠ 0 := by
    rintro rfl
    have : w629505 p n (0 : v174850 (fun _ : Unit => n)) = 0 :=
        by unfold w629505; exact map_zero _
    omega
  obtain ⟨v, w573381⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle : Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp w573381))
  have hsplit : w629505 p n a = w629505 p n (a - Finsupp.single v 1) + p ^ v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [w215898, w999492, one_mul]
  have hv1 : p ^ v.1.2 ≤ p ^ (n - 1) := Nat.pow_le_pow_right hp
      (by have h := v.2; change v.1.2 < n at h; omega)
  have w961853 : 0 < p ^ v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩

theorem w726926 (hn : 1 ≤ n) (l U : WittVector p S) (t : ℕ) {Q : S}
    (hQ : Q ∈ w754994 n l (t * p ^ (n - 1))) :
    U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * Q ∈ w754994 n (l * U) (t * p ^ (n - 1)) := by
  have w721131 : ∀ i, i < n → U.coeff 0 ^ (n * p ^ i) * l.coeff i ∈ w754994 n (l * U) (p ^ i) := by
    intro i hi
    have h := w252426 l U hi
    have : U.coeff 0 ^ (n * p ^ i) * l.coeff i =
        U.coeff 0 ^ ((n - (i + 1)) * p ^ i) * (U.coeff 0 ^ ((i + 1) * p ^ i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega : i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have w295639 : ∀ b : v174850 (fun _ : Unit => n),
      U.coeff 0 ^ (n * w629505 p n b) * w059431 n l b ∈ w754994 n (l * U)
          (w629505 p n b) := by
    intro b
    have hw : w629505 p n b = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
      unfold w629505
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := w548180 (n := n) (l * U) b.support
      (fun v => (U.coeff 0 ^ (n * p ^ v.1.2) * l.coeff v.1.2) ^ b v) (fun v => b v * p ^ v.1.2)
      fun v _ => w730450 _ (w721131 v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [w059431, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * x ∈ w754994 n (l * U)
        (t * p ^ (n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := w154139 (p := p) hn _ _ a rfl ha
    have hab : w059431 n l a = w059431 n l b * w059431 n l (a - b) := by
      rw [← w390624, add_tsub_cancel_of_le hb]
    have w924906 : w629505 p n b ≤ p ^ (n - 1) * (t + 1) := by
      have : p ^ (n - 1) * (t + 1) = t * p ^ (n - 1) + p ^ (n - 1) := by ring
      rw [this]; exact hb2.le
    have w354342 : n * w629505 p n b ≤ n * p ^ (n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n w924906
    have : U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1)) * w059431 n l a =
        (U.coeff 0 ^ (n * p ^ (n - 1) * (t + 1) - n * w629505 p n b) * w059431 n l (a - b)) *
          (U.coeff 0 ^ (n * w629505 p n b) * w059431 n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^
          (n * p ^ (n - 1) * (t + 1) - n * w629505 p n b + n * w629505 p n b) *
            (w059431 n l b * w059431 n l (a - b)) := by rw [Nat.sub_add_cancel w354342]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (w619074 _ hb1 (w295639 b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h

end Transfer

end w403962.w926509.w634088

end
