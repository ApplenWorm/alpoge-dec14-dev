import Mathlib
import P.M24465
import P.M60321

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w364250

open Polynomial

noncomputable section

section Coeff

variable {w927159 : Type} [Field w927159]

theorem w918057 (G : (w927159[X])[X]) (i : ℕ) :
    ((X : (w927159[X])[X]) ^ 2 * derivative G).coeff i = ((i : w927159[X]) - 1) * (X * G).coeff i := by
  rcases i with _ | _ | j
  · rw [coeff_X_pow_mul', if_neg (by omega), coeff_X_mul_zero]; simp
  · rw [coeff_X_pow_mul', if_neg (by omega)]; simp
  · rw [coeff_X_pow_mul', if_pos (by omega), coeff_X_mul, coeff_derivative]
    push_cast; ring_nf

theorem w553057 (G : (w927159[X])[X]) (i : ℕ) :
    (w007963 G).coeff i = 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (G.coeff (i + 1) * ((i : w927159[X]) + 1)) - ((i : w927159[X]) - 1) * (X * G).coeff i := by
  rw [w007963, coeff_sub, coeff_C_mul, w835224, add_mul, coeff_add, coeff_C_mul, coeff_derivative,
    w918057]
  ring

theorem w175642 (G : (w927159[X])[X]) (b c : w927159[X]) (i : ℕ) :
    ((C b - C c * X) * G).coeff i = b * G.coeff i - c * (X * G).coeff i := by
  rw [sub_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul]

end Coeff

section w820043

variable {w927159 K : Type} [Field w927159] [Field K] [Algebra w927159 K]

theorem w771070 (l r : K) (G : (w927159[X])[X]) (hG : G ≠ 0) (w000881 : ev l r G = 0)
    (hm1 : 1 ≤ G.natDegree)
    (w159613 : ∀ H : (w927159[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0)
    (hprim : ∀ c : w927159[X], C c ∣ G → IsUnit c) (hL : ev l r (w007963 G) = 0) :
    ∃ b : w927159[X], w007963 G = (C b - C (G.natDegree : w927159[X]) * X) * G := by
  set m := G.natDegree with hm
  set g := G.leadingCoeff with hg
  have hg0 : g ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set H := w007963 G + C (m : w927159[X]) * X * G with hH
  have w069535 : ∀ i, m < i → H.coeff i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hH, coeff_add, w553057, show C (m : w927159[X]) * X * G = C (m : w927159[X]) * (X * G) by ring,
      coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 by omega),
      coeff_eq_zero_of_natDegree_lt (show m < j + 1 + 1 by omega)]
    by_cases hj : j = m
    · subst hj; simp only [derivative_zero, mul_zero, zero_mul, sub_zero]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (show m < j by omega)]; simp
  have w830699 : H.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr w069535
  have w802918 : ev l r H = 0 := by
    rw [hH, w265443, w254328, w254328, hL, w000881]; simp
  set H' := C g * H - C (H.coeff m) * G with w837062
  have w260553 : ev l r H' = 0 := by
    rw [w837062, w606434, w254328, w254328, w802918, w000881]; simp
  have w099749 : ∀ i, m - 1 < i → H'.coeff i = 0 := by
    intro i hi
    rw [w837062, coeff_sub, coeff_C_mul, coeff_C_mul]
    by_cases w588651 : i = m
    · subst w588651
      have : G.coeff m = g := by rw [hg, hm]; rfl
      rw [this]; ring
    · rw [w069535 i (by omega), coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)]; ring
  have w231329 : H' = 0 := w159613 H' w260553 (by
    have := natDegree_le_iff_coeff_eq_zero.mpr w099749
    omega)
  have w157548 : C g ∣ C (H.coeff m) * G := ⟨H, by rw [w837062, sub_eq_zero] at w231329; rw [w231329]⟩
  obtain ⟨b, hb⟩ := w290733 G hprim g hg0 (H.coeff m) w157548
  refine ⟨b, ?_⟩
  have h1 : C g * H = C g * (C b * G) := by
    rw [w837062, sub_eq_zero] at w231329; rw [w231329, hb, C_mul, mul_assoc]
  have h2 : H = C b * G := mul_left_cancel₀ (by simpa using hg0) h1
  rw [hH] at h2
  linear_combination h2

end w820043

section Pure

variable {w927159 : Type} [Field w927159]

theorem v452230 (p : w927159[X]) (n : ℕ) : (2 * X * (X - 1) * derivative p).coeff (n + 1) =
    2 * ((n : w927159) * p.coeff n - ((n : w927159) + 1) * p.coeff (n + 1)) := by
  have e : (2 * X * (X - 1) * derivative p : w927159[X]) =
      C 2 * (X ^ 2 * derivative p) - C 2 * (X * derivative p) := by simp only [map_ofNat]; ring
  rw [e, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul, coeff_derivative]
  rcases n with _ | n
  · simp [coeff_derivative]
  · rw [if_pos (by omega), coeff_derivative]
    simp only [show n + 1 + 1 - 2 = n by omega]
    push_cast; ring

theorem w155518 (p : w927159[X]) : (2 * X * (X - 1) * derivative p).coeff 0 = 0 := by
  simp [mul_coeff_zero]

theorem v799816 (q : w927159[X]) (n : ℕ) : ((X ^ 2 - X) * q).coeff (n + 1) = (X * q).coeff n - q.coeff n := by
  rw [sub_mul, coeff_sub, pow_two, mul_assoc, coeff_X_mul, coeff_X_mul]

theorem w366979 (q : w927159[X]) : ((X ^ 2 - X) * q).coeff 0 = 0 := by
  simp [mul_coeff_zero]

variable (G : (w927159[X])[X]) (b : w927159[X])

theorem w689330 (w836084 : w007963 G = (C b - C (G.natDegree : w927159[X]) * X) * G) (i : ℕ) :
    2 * X * (X - 1) * derivative (G.coeff i) - (X ^ 2 - X) * (C ((i : w927159) + 1) * G.coeff (i + 1))
      - C ((i : w927159) - 1) * (X * G).coeff i
      = b * G.coeff i - C (G.natDegree : w927159) * (X * G).coeff i := by
  have h := congrArg (fun p => p.coeff i) w836084
  simp only [w553057, w175642] at h
  simp only [map_add, map_sub, map_natCast, map_one]
  linear_combination h

theorem w334836 (hprim : ∀ c : w927159[X], C c ∣ G → IsUnit c)
    (w836084 : w007963 G = (C b - C (G.natDegree : w927159[X]) * X) * G) (c : w927159) (hc : c * (c - 1) = 0) :
    b.eval c = 0 := by
  have hex : ∃ i, (G.coeff i).eval c ≠ 0 := by
    by_contra w264725
    simp only [not_exists, not_not] at w264725
    have : C (X - C c) ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr (fun i => dvd_iff_isRoot.mpr (w264725 i))
    exact not_isUnit_X_sub_C c (hprim _ this)
  classical
  obtain ⟨j, hj, w210225⟩ : ∃ j, (G.coeff j).eval c ≠ 0 ∧ ∀ i < j, (G.coeff i).eval c = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_not.mp (Nat.find_min hex hi)⟩
  have hxg : ((X * G).coeff j).eval c = 0 := by
    rcases j with _ | j'
    · simp
    · rw [coeff_X_mul]; exact w210225 j' (by omega)
  have h := congrArg (eval c) (w689330 G b w836084 j)
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_C, eval_one, hxg] at h
  have h3 : b.eval c * (G.coeff j).eval c = 0 := by
    linear_combination (-1 : w927159) * h + (2 * eval c (derivative (G.coeff j))
      - (((j : w927159) + 1) * eval c (G.coeff (j + 1)))) * hc
  exact (mul_eq_zero.mp h3).resolve_right hj

end Pure

section w802098

variable {w927159 : Type} [Field w927159] (G : (w927159[X])[X])

theorem v305056 (hG : G ≠ 0) : ∃ k i₀ : ℕ, (∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) ∧
    G.coeff i₀ ≠ 0 ∧ (G.coeff i₀).natDegree + i₀ = k := by
  obtain ⟨i₀, hi₀, w532320⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    (fun i => (G.coeff i).natDegree + i)
  refine ⟨_, i₀, fun i hi => ?_, mem_support_iff.mp hi₀, w532320.symm⟩
  exact Finset.le_sup (f := fun i => (G.coeff i).natDegree + i) (mem_support_iff.mpr hi)

theorem w703046 (k : ℕ) (hk : ∀ i, G.coeff i ≠ 0 → (G.coeff i).natDegree + i ≤ k) (i n : ℕ)
    (h : k + 1 < n + i) : ((X * G).coeff i).coeff n = 0 := by
  rcases i with _ | j
  · simp
  · rw [coeff_X_mul]
    by_cases hj : G.coeff j = 0
    · simp [hj]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk j hj; omega)

theorem w384365 (b : w927159[X]) (w836084 : w007963 G = (C b - C (G.natDegree : w927159[X]) * X) * G) (hG : G ≠ 0)
    (w055743 : b.eval 0 = 0) (hb1 : b.eval 1 = 0) : b = 0 := by
  by_contra hb
  have hb2 : 2 ≤ b.natDegree := by
    by_contra h
    have e := eq_X_add_C_of_natDegree_le_one (show b.natDegree ≤ 1 by omega)
    rw [e] at w055743 hb1 hb
    simp at w055743 hb1
    rw [w055743, add_zero] at hb1
    apply hb; rw [w055743, hb1]; simp
  obtain ⟨k, i₀, hk, hgi, w532320⟩ := v305056 G hG
  set d := (G.coeff i₀).natDegree with hd
  have h := congrArg (fun p => p.coeff (b.natDegree + d)) (w689330 G b w836084 i₀)
  simp only [coeff_sub, coeff_C_mul] at h
  have t1 : (2 * X * (X - 1) * derivative (G.coeff i₀)).coeff (b.natDegree + d) = 0 := by
    by_cases w579870 : d = 0
    · rw [eq_C_of_natDegree_eq_zero w579870]; simp
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (2 * X * (X - 1) : w927159[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_derivative_le (G.coeff i₀)
      have w694113 := natDegree_mul_le (p := (2 * X * (X - 1) : w927159[X])) (q := derivative (G.coeff i₀))
      omega
  have t2 : ((X ^ 2 - X) * (C ((i₀ : w927159) + 1) * G.coeff (i₀ + 1))).coeff (b.natDegree + d) = 0 := by
    by_cases hz : G.coeff (i₀ + 1) = 0
    · simp [hz]
    · apply coeff_eq_zero_of_natDegree_lt
      have e1 : (X ^ 2 - X : w927159[X]).natDegree ≤ 2 := by compute_degree
      have e2 := natDegree_C_mul_le ((i₀ : w927159) + 1) (G.coeff (i₀ + 1))
      have w694113 := natDegree_mul_le (p := (X ^ 2 - X : w927159[X])) (q := C ((i₀ : w927159) + 1) * G.coeff (i₀ + 1))
      have w033666 := hk (i₀ + 1) hz
      omega
  have w823203 := w703046 G k hk i₀ (b.natDegree + d) (by omega)
  have w748634 : (b * G.coeff i₀).coeff (b.natDegree + d) = b.leadingCoeff * (G.coeff i₀).leadingCoeff := by
    rw [hd]; exact coeff_mul_degree_add_degree _ _
  rw [t1, t2, w823203, w748634] at h
  simp at h
  rcases h with h | h
  · exact hb h
  · exact hgi h

end w802098

section Top

variable {w927159 : Type} [Field w927159] [CharZero w927159] (G : (w927159[X])[X])

theorem w615759 (w836084 : w007963 G = (C 0 - C (G.natDegree : w927159[X]) * X) * G) (hG : G ≠ 0)
    (hm1 : 1 ≤ G.natDegree) : False := by
  obtain ⟨k, i₀, hk, hgi, w532320⟩ := v305056 G hG
  set m := G.natDegree with hm
  have w459039 : ∀ i n, k < n + i → (G.coeff i).coeff n = 0 := by
    intro i n h
    by_cases hi : G.coeff i = 0
    · simp [hi]
    · exact coeff_eq_zero_of_natDegree_lt (by have := hk i hi; omega)
  have w062960 : m ≤ k := by
    have hgm : G.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hG
    have := hk m hgm; omega
  have w465394 : ∀ i, 2 * X * (X - 1) * derivative (G.coeff i)
      - (X ^ 2 - X) * (C ((i : w927159) + 1) * G.coeff (i + 1))
      - C ((i : w927159) - 1) * (X * G).coeff i + C (m : w927159) * (X * G).coeff i = 0 := by
    intro i; linear_combination w689330 G 0 w836084 i
  set a : ℕ → w927159 := fun i => (G.coeff i).coeff (k - i) with ha
  have w619423 : ∀ j, k < j → a j = 0 := fun j hj => w459039 j (k - j) (by omega)
  have hXC : ∀ (c : w927159) (p : w927159[X]) (n : ℕ), (X * (C c * p)).coeff n = c * (X * p).coeff n := by
    intro c p n; rw [show X * (C c * p) = C c * (X * p) by ring, coeff_C_mul]
  have w093696 : ∀ i, (X * G.coeff i).coeff (k + 1 - i) = a i := by
    intro i
    by_cases hi : k + 1 - i = 0
    · rw [hi, coeff_X_mul_zero]; exact (w619423 i (by omega)).symm
    · obtain ⟨n, hn⟩ : ∃ n, k + 1 - i = n + 1 := ⟨k - i, by omega⟩
      rw [hn, coeff_X_mul]; simp only [ha]; congr 1; omega
  have w669257 : 2 * (k : w927159) * a 0 - a 1 = 0 := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (k + 1)) (w465394 0)
    simp only [coeff_add, coeff_sub, coeff_zero, v452230, v799816, coeff_C_mul, coeff_X_mul_zero, hXC] at h
    have e1 := w093696 1
    rw [w459039 0 (k + 1) (by omega), w459039 (0 + 1) k (by omega), show k + 1 - 1 = k by omega] at *
    simp only [ha, Nat.sub_zero] at e1 ⊢
    rw [e1] at h
    linear_combination h
  have w452652 : ∀ j, 2 * ((k : w927159) - j - 1) * a (j + 1) - ((j : w927159) + 2) * a (j + 2)
      + ((m : w927159) - j) * a j = 0 := by
    intro j
    by_cases hjk : k < j
    · rw [w619423 j hjk, w619423 (j + 1) (by omega), w619423 (j + 2) (by omega)]; ring
    by_cases w195378 : j = k
    · subst w195378
      have h := congrArg (fun p => p.coeff 0) (w465394 (j + 1))
      simp only [coeff_add, coeff_sub, w155518, w366979, coeff_C_mul, coeff_X_mul, coeff_zero] at h
      rw [w619423 (j + 1) (by omega), w619423 (j + 2) (by omega)]
      have e : a j = (G.coeff j).coeff 0 := by simp [ha]
      rw [e]; push_cast at h ⊢; linear_combination h
    obtain ⟨n, hn⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    have h := congrArg (fun p => p.coeff (n + 1)) (w465394 (j + 1))
    simp only [coeff_add, coeff_sub, v452230, v799816, coeff_C_mul, hXC, coeff_X_mul, coeff_zero] at h
    have e1 : (X * G.coeff (j + 1 + 1)).coeff n = a (j + 2) := by
      rw [show n = k + 1 - (j + 2) by omega]; exact w093696 (j + 2)
    have e2 : (G.coeff (j + 1)).coeff n = a (j + 1) := by simp only [ha]; congr 1; omega
    have w694113 : (G.coeff (j + 1)).coeff (n + 1) = 0 := w459039 _ _ (by omega)
    have w033666 : (G.coeff (j + 1 + 1)).coeff n = 0 := w459039 _ _ (by omega)
    have w574061 : (G.coeff j).coeff (n + 1) = a j := by simp only [ha]; congr 1; omega
    rw [e1, e2, w694113, w033666, w574061] at h
    have hn' : (n : w927159) = (k : w927159) - j - 1 := by rw [hn]; push_cast; ring
    rw [hn'] at h; push_cast at h ⊢; linear_combination h
  set A : w927159[X] := ∑ i ∈ Finset.range (k + 2), monomial i (a i) with w948971
  have w539986 : ∀ j, A.coeff j = a j := by
    intro j
    simp only [w948971, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; simp only [Finset.mem_range, not_lt] at hj; simp [w619423 j (by omega)]
  have hA : (X + C 1) ^ 2 * derivative A = (C (2 * (k : w927159)) + C (m : w927159) * X) * A := by
    have e : (X + C (1 : w927159)) ^ 2 * derivative A =
        X ^ 2 * derivative A + C 2 * (X * derivative A) + derivative A := by
      simp only [map_one, map_ofNat]; ring
    rw [e]
    ext j
    simp only [coeff_add, coeff_C_mul, add_mul, mul_assoc]
    rcases j with _ | _ | t
    · simp [coeff_derivative, w539986]
      linear_combination -w669257
    · simp [coeff_X_pow_mul', coeff_derivative, w539986, coeff_X_mul]
      linear_combination -(w452652 0)
    · rw [coeff_X_pow_mul', if_pos (by omega)]
      simp [coeff_derivative, w539986, coeff_X_mul]
      have := w452652 (t + 1)
      push_cast at this ⊢
      linear_combination -this
  have w671926 : A ≠ 0 := by
    intro h0
    have := w539986 i₀
    rw [h0, coeff_zero] at this
    have e : a i₀ = (G.coeff i₀).leadingCoeff := by
      simp only [ha, leadingCoeff]; congr 1; omega
    exact leadingCoeff_ne_zero.mpr hgi (e ▸ this.symm)
  refine w058496 A w671926 (2 * (k : w927159)) (m : w927159) hA ?_
  have e : (2 * (k : w927159) - m) = ((2 * k - m : ℕ) : w927159) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e]; exact_mod_cast (show 2 * k - m ≠ 0 by omega)

end Top

section Main

theorem w270130 : w315839 := by
  intro w927159 K _ _ _ _ s w396367 l hS r w784529
  obtain ⟨-, hfin, hdl, -, -⟩ := hS
  have hl := w017294 w396367 l hdl
  have hinj : Function.Injective (aeval l : w927159[X] →ₐ[w927159] K) := transcendental_iff_injective.mp hl
  obtain ⟨w400965, w736210, w215382⟩ := w424925 l r hl (w185172 s l hfin hl r)
  classical
  have hex : ∃ m, ∃ G : (w927159[X])[X], G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = m :=
    ⟨_, w400965, w736210, w215382, rfl⟩
  have w058347 : ∃ d, ∃ G : (w927159[X])[X], (G ≠ 0 ∧ ev l r G = 0 ∧ G.natDegree = Nat.find hex) ∧
      G.leadingCoeff.natDegree = d := by
    obtain ⟨G, hG⟩ := Nat.find_spec hex; exact ⟨_, G, hG, rfl⟩
  obtain ⟨G, ⟨hG, w000881, hm⟩, hd⟩ := Nat.find_spec w058347
  have w159613 : ∀ H : (w927159[X])[X], ev l r H = 0 → H.natDegree < G.natDegree → H = 0 := by
    intro H hH hlt
    by_contra w152520
    rw [hm] at hlt
    exact Nat.find_min hex hlt ⟨H, w152520, hH, rfl⟩
  have hprim : ∀ c : w927159[X], C c ∣ G → IsUnit c := by
    rintro c ⟨w979360, w417284⟩
    have hc0 : c ≠ 0 := by rintro rfl; simp at w417284; exact hG w417284
    have w833019 : w979360 ≠ 0 := by rintro rfl; simp at w417284; exact hG w417284
    have w039659 : ev l r w979360 = 0 := by
      rw [w417284, w254328, w194685] at w000881
      exact (mul_eq_zero.mp w000881).resolve_left (fun h => hc0 (hinj (by rw [h, map_zero])))
    have w717103 : w979360.natDegree = Nat.find hex := by rw [← hm, w417284, natDegree_C_mul hc0]
    have hlc : G.leadingCoeff.natDegree = c.natDegree + w979360.leadingCoeff.natDegree := by
      rw [w417284, leadingCoeff_mul, leadingCoeff_C, natDegree_mul hc0 (leadingCoeff_ne_zero.mpr w833019)]
    have h1 := Nat.find_min' w058347 ⟨w979360, ⟨w833019, w039659, w717103⟩, rfl⟩
    have hc : c.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hc
    obtain ⟨c0, rfl⟩ := hc
    have : c0 ≠ 0 := by rintro rfl; exact hc0 (by simp)
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr this)
  have hm1 : 1 ≤ G.natDegree := by
    by_contra h0
    have w783849 : G.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero w783849, w194685] at w000881
    have : G.coeff 0 = 0 := hinj (by rw [w000881, map_zero])
    exact hG (by rw [eq_C_of_natDegree_eq_zero w783849, this, map_zero])
  have hL := w211562 w396367 l r hdl w784529 G w000881
  obtain ⟨b, hb⟩ := w771070 l r G hG w000881 hm1 w159613 hprim hL
  have w055743 := w334836 G b hprim hb 0 (by ring)
  have hb1 := w334836 G b hprim hb 1 (by ring)
  have hbz := w384365 G b hb hG w055743 hb1
  rw [hbz] at hb
  exact w615759 G hb hG hm1

theorem w889535 (hM2 : v773960) : w654583 := w314402 hM2 w270130

end Main

end

end w733392.M.w364250
