import P.M48899
import P.M19582

noncomputable section
namespace w403962.w926509
open w357961 w357961.w560388.w846893 MvPolynomial

section Count
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def w632895 : Fin n ⊕ Fin (n - 1) → v973332 (w635352 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩

def w952896 (hn : 1 ≤ n) : v973332 (w635352 n) := ⟨(1, 0), hn⟩

theorem w160632 : Function.Injective (w632895 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v : v973332 (w635352 n) => v.1.2) h))
  · exact absurd (congrArg (fun v : v973332 (w635352 n) => v.1.1) h) (by simp [w632895])
  · exact absurd (congrArg (fun v : v973332 (w635352 n) => v.1.1) h) (by simp [w632895])
  · have h' : i.1 + 1 = j.1 + 1 := congrArg (fun v : v973332 (w635352 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem w905898 (hn : 1 ≤ n) (s : Fin n ⊕ Fin (n - 1)) : w632895 s ≠ w952896 hn := by
  intro h
  rcases s with j | j
  · have h' : (0 : Fin 2) = 1 := congrArg (fun v : v973332 (w635352 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h' : j.1 + 1 = 0 := congrArg (fun v : v973332 (w635352 n) => v.1.2) h
    omega

theorem w330542 (hn : 1 ≤ n) (v : v973332 (w635352 n)) (w573381 : v ≠ w952896 hn) : ∃ s,
    w632895 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj' : j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl w573381
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩

theorem w324739 (hn : 1 ≤ n) (f : v973332 (w635352 n) → ℝ) :
    ∑ v, f v = f (w952896 hn) + ∑ s, f (w632895 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (w952896 hn))]
  congr 1
  have h : Finset.univ.erase (w952896 hn) = Finset.univ.image w632895 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨w330542 hn v, by rintro ⟨s, rfl⟩; exact w905898 hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => w160632 hab]

theorem v551194 {σ : Type} [Fintype σ] (w : σ → ℝ) (a : σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v : ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ fun i => zero_smul ℕ (w i)]
  simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem w589578 (hn : 1 ≤ n) (ω : Fin 2 → ℝ) (a : v174850 (w635352 n)) :
    v957260 p ω a = a (w952896 hn) * (ω 1 * w269440 p (w952896 hn)) +
      ∑ s, (a (w632895 s) : ℝ) * (ω (w632895 s).1.1 * w269440 p (w632895 s)) := by
  unfold v957260
  rw [v551194, w324739 hn]
  rfl

theorem w246616 : w330731 1 = 0 := by simp [w330731]

omit [Fact p.Prime] in
theorem w473684 (hn : 1 ≤ n) : w269440 p (w952896 hn) = (p : ℝ) / (p : ℝ) ^ n := by
  show (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n = _
  rw [zero_add, pow_one]

def w376250 (p n : ℕ) (lam : ℝ) (s : Fin n ⊕ Fin (n - 1)) : ℝ :=
  (1 + lam * w330731 (w632895 s).1.1) * w269440 p (w632895 s)

theorem w345321 {lam : ℝ} (w605702 : 0 ≤ lam)
    (s : Fin n ⊕ Fin (n - 1)) : 0 < w376250 p n lam s := by
  have hx : 0 ≤ w330731 (w632895 s).1.1 := by unfold w330731; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (w267481 (p := p) _)

def w287886 (a : v174850 (w635352 n)) : (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (w632895 s)

theorem w999022 (a : v174850 (w635352 n)) (s : Fin n ⊕ Fin (n - 1)) :
    w287886 a s = a (w632895 s) := rfl

omit [Fact p.Prime] in
theorem w514751 (hn : 1 ≤ n) (lam : ℝ) (a : v174850 (w635352 n)) :
    Finsupp.weight (w376250 p n lam) (w287886 a) =
      v957260 p 1 a - a (w952896 hn) * w269440 p (w952896 hn) + lam * v957260 p w330731 a := by
  rw [v551194, w589578 hn 1 a, w589578 hn w330731 a]
  simp only
      [w999022, w376250, Pi.one_apply, one_mul, w246616, zero_mul, mul_zero,
      zero_add]
  have h : ∀ s, (a (w632895 s) : ℝ) *
      ((1 + lam * w330731 (w632895 s).1.1) * w269440 p (w632895 s)) =
      a (w632895 s) * w269440 p (w632895 s) +
        lam * (a (w632895 s) * (w330731 (w632895 s).1.1 * w269440 p (w632895 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

omit [Fact p.Prime] in
theorem w381521 (lam : ℝ) :
    ∏ s, w376250 p n lam s = (1 + lam) ^ n * ∏ s, w269440 p (w632895 (n := n) s) := by
  simp only [w376250, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [w632895, w330731]

theorem w053060 (hn : 1 ≤ n) : Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem w420606 {q : ℝ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range m, q ^ (j + 1) ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0 : 0 ≤ q ^ m := pow_nonneg (by linarith) m
    nlinarith

theorem w642301 (hn : 1 ≤ n) {lam : ℝ} (w605702 : 0 ≤ lam) :
    ∑ s, w376250 p n lam s ≤ 2 * (2 + lam) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (by linarith) n
  have hA : ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p : ℝ) ^ (j + 1)) n]
    exact w420606 hp2 n
  have hB : ∑ j : Fin (n - 1), (p : ℝ) ^ (j.1 + 1 + 1) / (p : ℝ) ^ n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p : ℝ) ^ (j + 1 + 1)) (n - 1)]
    have h1 : ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [w420606 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA : ∑ j : Fin n, w376250 p n lam (.inl j) = (1 + lam) * ∑ j : Fin n, (p : ℝ) ^ (j.1 + 1) /
      (p : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [w376250, w632895, w330731, w269440]
  have eB : ∑ j : Fin (n - 1), w376250 p n lam (.inr j) = ∑ j : Fin (n - 1), (p : ℝ) ^
      (j.1 + 1 + 1) / (p : ℝ) ^ n :=
    Finset.sum_congr rfl fun j _ => by simp [w376250, w632895, w330731, w269440]
  rw [eA, eB]
  nlinarith


theorem w230796 (hn : 1 ≤ n) {a b : v174850 (w635352 n)} {γ : ℝ} (ha : v957260 p 1 a = γ)
    (hb : v957260 p 1 b = γ) (h : w287886 a = w287886 b) : a = b := by
  have hs : ∀ s, a (w632895 s) = b (w632895 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases w573381 : v = w952896 hn
  · subst w573381
    have e1 := w589578 (p := p) hn 1 a
    have e2 := w589578 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := w267481 (p := p) (w952896 hn)
    have h' : (a (w952896 hn) : ℝ) * w269440 p (w952896 hn) = b (w952896 hn) * w269440 p (w952896 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := w330542 hn v w573381
    exact hs s

theorem w134782 (hn : 1 ≤ n) {lam : ℝ} (w605702 : 0 ≤ lam) (e ν : ℕ) :
    ((w614481 p n e ν).ncard : ℝ) ≤ ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, w269440 p (w632895 (n := n) s))) := by
  have hw := w345321 (p := p) (n := n) w605702
  have hT : 0 ≤ (e : ℝ) + lam * ν := by
    have := mul_nonneg w605702 (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (w614481 p n e ν).ncard ≤
      {b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (w376250 p n lam) b ≤ (e : ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn w287886 ?_ ?_ (w453686 hw _)
    · rintro a ⟨w350689, w158765⟩
      change Finsupp.weight (w376250 p n lam) (w287886 a) ≤ (e : ℝ) + lam * ν
      rw [w514751 hn, w350689]
      have h0 : 0 ≤ (a (w952896 hn) : ℝ) * w269440 p (w952896 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (w267481 (p := p) _).le
      have h2 : lam * v957260 p w330731 a ≤ lam * ν := mul_le_mul_of_nonneg_left w158765.le w605702
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact w230796 hn ha hb hab
  have h2 := v708517 hw hT
  rw [w053060 hn, w381521] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS : 0 ≤ ∑ s, w376250 p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have w239942 : 0 < 1 + lam := by linarith
  have hP : 0 < ∏ s, w269440 p (w632895 (n := n) s) := Finset.prod_pos fun s _ => w267481 (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [w642301 (p := p) hn w605702]) _

def w390922 (p : ℕ) (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) : v174850 (w635352 n) :=
  Finsupp.single (w952896 hn) (e * p ^ (n - 1) - ∑ s, b s * p ^ (w632895 s).1.2)
      + Finsupp.mapDomain w632895 b

omit [Fact p.Prime] in
theorem w918514 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s : Fin n ⊕ Fin (n - 1)) : w390922 p hn e b (w632895 s) = b s := by
  rw [w390922, Finsupp.add_apply, Finsupp.single_eq_of_ne (w905898 hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective w160632 b s

omit [Fact p.Prime] in
theorem w329172 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    w390922 p hn e b (w952896 hn) = e * p ^ (n - 1) - ∑ s, b s * p ^ (w632895 s).1.2 := by
  rw [w390922, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact w905898 hn s hs),
        add_zero]

theorem w628655 (hn : 1 ≤ n) (e : ℕ) (b : (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb : Finsupp.weight (fun s => w269440 p (w632895 s)) b < e) : v957260 p 1
        (w390922 p hn e b) = e := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : (p : ℝ) ^ n = p * (p : ℝ) ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : ∑ s, (b s : ℝ) * w269440 p (w632895 s) =
      p * ((∑ s, b s * p ^ (w632895 s).1.2 : ℕ) : ℝ) / (p : ℝ) ^ n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s : ℝ) * ((p : ℝ) ^ ((w632895 s).1.2 + 1) / (p : ℝ) ^ n) = _
    rw [pow_succ]
    ring
  rw [v551194, key] at hb
  have hM : ∑ s, b s * p ^ (w632895 s).1.2 ≤ e * p ^ (n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2 : (p : ℝ) * ((∑ s, b s * p ^ (w632895 s).1.2 : ℕ) : ℝ) < p *
        ((e : ℝ) * (p : ℝ) ^ (n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [w589578 hn 1, w329172]
  simp only [w918514, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, w473684, hpn]
  push_cast
  field_simp
  ring

theorem w947495 (hn : 1 ≤ n) (e : ℕ) (he : 0 < e) :
    (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, w269440 p (w632895 (n := n) s)) ≤
      (w855480 p n e).ncard := by
  have hw : ∀ s, 0 < w269440 p (w632895 (n := n) s) := fun s => w267481 (p := p) _
  have h1 := w574760 hw (T := (e : ℝ)) (by exact_mod_cast he)
  rw [w053060 hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (w390922 p hn e) (fun b hb => w628655 hn e b hb) ?_
    ((w563870 (p := p) (dep := w635352 n) (e : ℝ)).subset fun a (ha : v957260 p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← w918514 (p := p) hn e b s, h, w918514]

theorem w552360 (hn : 1 ≤ n) {d e ν : ℕ} {lam : ℝ} (he : 0 < e) (w605702 : 0 ≤ lam)
    (h : (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^
        (2 * n)) :
    d * (w614481 p n e ν).ncard < (w855480 p n e).ncard := by
  have w974735 := w134782 (p := p) hn w605702 e ν
  have w800715 := w947495 (p := p) hn e he
  obtain ⟨E, hE⟩ : ∃ E, E = (e : ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h w974735
  have w681963 : (0 : ℝ) < e := by exact_mod_cast he
  have heE : (e : ℝ) ≤ E := by
    have := mul_nonneg w605702 (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos : 0 < E := w681963.trans_le heE
  have w239942 : 0 < 1 + lam := by linarith
  have hN : 2 * n = (2 * n - 1) + 1 := by omega
  have h' : (d : ℝ) * E ^ (2 * n - 1) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2 : (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e ≤ (1 + lam) ^ n * (e : ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos w239942 n).le (pow_nonneg w681963.le _))
    have h3 : (d : ℝ) * E ^ (2 * n - 1) * E < (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * E :=
      calc (d : ℝ) * E ^ (2 * n - 1) * E = d * (E ^ (2 * n - 1) * E) := by ring
        _ < (1 + lam) ^ n * ((e : ℝ) ^ (2 * n - 1) * e) := h
        _ = (1 + lam) ^ n * (e : ℝ) ^ (2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP : 0 < ∏ s, w269440 p (w632895 (n := n) s) := Finset.prod_pos fun s _ => w267481 (p := p) _
  have hF : (0 : ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid : (d : ℝ) *
      (E ^ (2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam) ^ n * ∏ s, w269440 p (w632895 (n := n) s)))) <
      (e : ℝ) ^ (2 * n - 1) / ((2 * n - 1).factorial * ∏ s, w269440 p (w632895 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin : ((d * (w614481 p n e ν).ncard : ℕ) : ℝ) < (w855480 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left w974735 (Nat.cast_nonneg d)).trans_lt (hmid.trans_le w800715)
  exact_mod_cast hfin

end Count

theorem w933958 : w964252 := by
  intro n d e ν lam hn he w605702 h
  exact w795614 n d e ν fun p _ => w552360 (p := p) hn he w605702 h

end w403962.w926509

end
