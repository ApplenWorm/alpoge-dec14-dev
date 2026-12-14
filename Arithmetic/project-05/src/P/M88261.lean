module
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w316152
open MvPolynomial

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : w725540 law V)

def w550705 (α : V → V) (D : ℕ) : Prop :=
  ∃ (N : ℕ) (g : Fin N → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ), (∀ j l, (g j l).totalDegree ≤ D) ∧
    (∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0) ∧
    ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)

def w874027 (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree

variable {c}

private theorem w101261 {α : V → V} {D : ℕ} {ι : Type} [Fintype ι]
    (g : ι → Fin (r + 1) → MvPolynomial (Fin (r + 1)) κ) (w795580 : ∀ j l, (g j l).totalDegree ≤ D)
    (hc : ∀ {v x}, c.Has v x → ∃ j, (fun l => eval x (g j l)) ≠ 0)
    (hs : ∀ {v x}, c.Has v x → ∀ j, (fun l => eval x (g j l)) ≠ 0 → c.Has (α v) fun l => eval x (g j l)) :
    w550705 c α D :=
  ⟨Fintype.card ι, fun j => g ((Fintype.equivFin ι).symm j), fun j l => w795580 _ l,
    fun hx => let ⟨j, hj⟩ := hc hx; ⟨Fintype.equivFin ι j, by simpa using hj⟩, fun hx _ hj => hs hx _ hj⟩

private theorem w152765 {σ τ : Type} (f : σ → MvPolynomial τ κ) (p : MvPolynomial σ κ) {D : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ D) : (bind₁ f p).totalDegree ≤ p.totalDegree * D := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ m.support, (f i ^ m i).totalDegree ≤ ∑ i ∈ m.support, m i * D :=
        Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ = (m.sum fun _ e => e) * D := by rw [Finsupp.sum, Finset.sum_mul]
    _ ≤ p.totalDegree * D := Nat.mul_le_mul_right _ (le_totalDegree hm)

theorem w550705.mono {α : V → V} {D D' : ℕ} (h : w550705 c α D) (hD : D ≤ D') :
    w550705 c α D' := by
  obtain ⟨N, g, w795580, hc, hs⟩ := h
  exact ⟨N, g, fun j l => (w795580 j l).trans hD, hc, hs⟩

variable (c) in
theorem w664699 : w550705 c id 1 := by
  refine w101261 (ι := Unit) (fun _ l => X l) (fun _ l => by simp) (fun hx => ⟨(), ?_⟩)
    (fun hx _ _ => ?_)
  · simpa using c.ne_zero hx
  · simpa using hx

theorem w550705.v121055 {α β : V → V} {D D' : ℕ} (hα : w550705 c α D) (hβ : w550705 c β D') :
    w550705 c (fun v => α v - β v) ((w874027 law + 2) * max D D') := by
  obtain ⟨N, g, hg, w783857, hgs⟩ := hα
  obtain ⟨N', h, hh, w270960, w136683⟩ := hβ
  have heval : ∀ (a : Fin N) (b : Fin N') (x : Fin (r + 1) → κ) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ),
      eval x (bind₁ (Sum.elim (g a) (h b)) p) =
        eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) p := by
    intro a b x p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp => cases s <;> simp [hp]
  refine w101261 (ι := Fin n × Fin N × Fin N' × Fin (r + 1) × Fin (r + 1))
    (fun k l => g k.2.1 k.2.2.2.1 * h k.2.2.1 k.2.2.2.2 * bind₁ (Sum.elim (g k.2.1) (h k.2.2.1)) (law k.1 l))
    (fun k l => ?_) (fun {v x} hx => ?_) (fun {v x} hx k hk => ?_)
  · obtain ⟨j, a, b, i, i'⟩ := k
    have w451795 : (law j l).totalDegree ≤ w874027 law :=
      Finset.le_sup (f := fun p : Fin n × Fin (r + 1) => (law p.1 p.2).totalDegree) (Finset.mem_univ (j, l))
    have hsub := w152765 (Sum.elim (g a) (h b)) (law j l) (D := max D D') (by
      rintro (s | s)
      · exact (hg a s).trans (le_max_left _ _)
      · exact (hh b s).trans (le_max_right _ _))
    refine (totalDegree_mul _ _).trans ?_
    refine (Nat.add_le_add (totalDegree_mul _ _) hsub).trans ?_
    have h1 := hg a i
    have h2 := hh b i'
    have h3 := Nat.mul_le_mul_right (max D D') w451795
    nlinarith [le_max_left D D', le_max_right D D']
  · obtain ⟨a, ha⟩ := w783857 hx
    obtain ⟨b, hb⟩ := w270960 hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨i', hi'⟩ := Function.ne_iff.mp hb
    obtain ⟨j, l, hl⟩ := c.complete (hgs hx a ha) (w136683 hx b hb)
    refine ⟨(j, a, b, i, i'), Function.ne_iff.mpr ⟨l, ?_⟩⟩
    simp only [eval_mul, heval, Pi.zero_apply]
    exact mul_ne_zero (mul_ne_zero hi hi') hl
  · obtain ⟨j, a, b, i, i'⟩ := k
    simp only [eval_mul, heval] at hk ⊢
    set L : Fin (r + 1) → κ := fun l => eval (Sum.elim (fun l => eval x (g a l)) fun l => eval x (h b l)) (law j l)
    have hA : eval x (g a i) ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hB : eval x (h b i') ≠ 0 := fun h0 => hk (funext fun l => by simp [h0])
    have hL : L ≠ 0 := fun h0 => hk (funext fun l => by
      have h1 := congrFun h0 l
      simp only [L, Pi.zero_apply] at h1
      simp [h1])
    have w093696 : (fun l => eval x (g a l)) ≠ 0 := Function.ne_iff.mpr ⟨i, hA⟩
    have w755456 : (fun l => eval x (h b l)) ≠ 0 := Function.ne_iff.mpr ⟨i', hB⟩
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hL
    have hdiff := c.sound (hgs hx a w093696) (w136683 hx b w755456) j l hl
    refine (c.w539326 hdiff).mpr ⟨eval x (g a i) * eval x (h b i'), mul_ne_zero hA hB, ?_⟩
    funext l
    simp [L]

variable (c) in
theorem w298123 {q : ℕ} (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q)
    (i : ℕ) : w550705 c ⇑(π ^ i) (q ^ i) := by
  have key : ∀ i v x, c.Has v x → c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
    intro i
    induction i with
    | zero => intro v x hx; simpa using hx
    | succ i ih =>
      intro v x hx
      rw [pow_succ', Module.End.mul_apply]
      simpa [← pow_mul, pow_succ] using hπ _ _ (ih v x hx)
  refine w101261 (ι := Unit) (fun _ l => X l ^ q ^ i) (fun _ l => by simp)
    (fun hx => ⟨(), ?_⟩) (fun hx _ _ => by simpa using key i _ _ hx)
  obtain ⟨l, hl⟩ := Function.ne_iff.mp (c.ne_zero hx)
  exact Function.ne_iff.mpr ⟨l, by simp only [map_pow, eval_X, Pi.zero_apply]; exact pow_ne_zero _ hl⟩


private theorem w550705.v796781 {α β : V → V} {D : ℕ} (hα : w550705 c α D)
    (hβ : w550705 c β D) : w550705 c (fun v => α v - β v) ((w874027 law + 2) * D) := by
  simpa using hα.v121055 hβ

private theorem w550705.v665726 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    w550705 c (fun _ => 0) ((w874027 law + 2) * d) := by
  simpa using hP.v796781 hP

private theorem w980952 {P : V → V} {d : ℕ} (hP : w550705 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → w550705 c (fun v => m • P v) ((w874027 law + 2) ^ (4 * t + 1) * d) := by
  set E := w874027 law + 2
  have w400209 : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using hP.v665726
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have w143579 : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have w129952 : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right w400209 (show 1 ≤ 4 * t + 1 by omega))
    have w120795 : A ≤ E * A := Nat.le_mul_of_pos_left A w400209
    have w462571 : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have w512847 := hP.v665726.mono w129952
    have hneg : w550705 c (fun v => -(k • P v)) (E * A) := by simpa using w512847.v796781 hK
    have heven : w550705 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := (hK.mono w120795).v796781 hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have w777271 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))
    rcases hm' with rfl | rfl
    · rw [w462571]; exact heven.mono w777271
    · have w090764 : w550705 c (fun v => -P v) (E * A) := by simpa using w512847.v796781 (hP.mono w143579)
      have h := heven.v796781 (w090764.mono (Nat.le_mul_of_pos_left _ w400209))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, w462571]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right w400209 (by norm_num))

private theorem w979565 {P : V → V} {d : ℕ} (hP : w550705 c P d) {s : ℕ} {a : ℤ}
    (ha : |a| < 2 ^ s) : w550705 c (fun v => a • P v) ((w874027 law + 2) ^ (4 * s + 2) * d) := by
  have w400209 : 0 < w874027 law + 2 := by omega
  have w462571 : (w874027 law + 2) ^ (4 * s + 2) * d =
      (w874027 law + 2) * ((w874027 law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := w980952 hP s m hm
    simp only [natCast_zsmul]
    rw [w462571]
    exact h.mono (Nat.le_mul_of_pos_left _ w400209)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := w980952 hP s m hm
    have w512847 := hP.v665726.mono (Nat.mul_le_mul_right d (show w874027 law + 2 ≤ (w874027 law + 2) ^ (4 * s + 1) by
      simpa using Nat.pow_le_pow_right w400209 (show 1 ≤ 4 * s + 1 by omega)))
    rw [w462571]
    simpa using w512847.v796781 h

private theorem w496011 {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, w550705 c (f i) D) →
      w550705 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v) ((w874027 law + 2) ^ (3 * n) * D) := by
  set E := w874027 law + 2
  have w400209 : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have w512847 := (hf 0 (by omega)).v665726
    have hneg : w550705 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using w512847.v796781 ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D w400209))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right w400209 (by omega))
    have w347809 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right w400209 (by omega))
    have h := (hS.mono hB1).v796781 (hneg.mono w347809)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c) in
theorem w917308 {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) :
    ∃ M : ℕ, 0 < M ∧ ∀ K : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ (s : ℕ) (φ : Polynomial ℤ), φ.natDegree ≤ K →
      (∀ i, |φ.coeff i| < 2 ^ s) → w550705 c ⇑(Polynomial.aeval π φ) (C * M ^ s) := by
  have hQ : 0 < max q 1 := by omega
  refine ⟨(w874027 law + 2) ^ 4, by positivity, fun K => ⟨(w874027 law + 2) ^ (3 * K + 2) * max q 1 ^ K,
    by positivity, fun s φ hK w639332 => ?_⟩⟩
  have w220495 : ∀ i ≤ K, w550705 c (fun v => φ.coeff i • (π ^ i) v)
      ((w874027 law + 2) ^ (4 * s + 2) * max q 1 ^ K) := fun i hi =>
    w979565 ((w298123 c π hπ i).mono
      ((Nat.pow_le_pow_left (le_max_left q 1) i).trans (Nat.pow_le_pow_right hQ hi))) (w639332 i)
  have hsum := w496011 (f := fun i v => φ.coeff i • (π ^ i) v) K w220495
  have w990265 : ⇑(Polynomial.aeval π φ) = fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [w990265]
  refine hsum.mono (le_of_eq ?_)
  generalize w874027 law + 2 = E
  rw [← pow_mul]
  ring

end w387988.w430892.w316152
