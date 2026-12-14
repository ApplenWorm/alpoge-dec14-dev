module
public import P.M69832
public import P.M54617
public import P.M72438

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem w784157 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : v992012 a P) : v992012 b P :=
  (w951798 σ σ a b P P).1 hab h

private theorem w892698 {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : v992012 a P) :
    v992012 (m + a) (C (m : ℤ) * P) :=
  (w951798 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((w951798 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem w878782 {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, v992012 a (f i)) :
    v992012 (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((w951798 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (w951798 σ σ a a 0 0).2.1

end Bounds

private theorem w794847 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (w793167 : A →+* B) (w868515 : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, w868515 (w793167 (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, w868515 (w793167 (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite w793167, apply_ite w868515, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem w320235 {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (w383236 y β / y c ^ n) =
      ∑ i, w383236 y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [w383236]
  | n + 1, β => by
    have ih := w320235 D y hc n (Fin.tail β)
    have hm : w383236 y β = y (β 0) * w383236 y (Fin.tail β) := by
      rw [w383236, Fin.prod_univ_succ]
      rfl
    have e : w383236 y β / y c ^ (n + 1) = y (β 0) / y c * (w383236 y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (w383236 y (Fin.tail β) / y c ^ n) +
        w383236 y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (w383236 y (Fin.tail β) / y c ^ n)) +
        w383236 y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : w383236 y (Function.update β 0 c) = y c * w383236 y (Fin.tail β) := by
      rw [w383236, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, w383236 y (Function.update β i.succ c) =
        y (β 0) * w383236 y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [w383236, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (w383236 y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, w383236 y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, w597629 D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem w648707 {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ} {T : w651927 g M}
    (hL : w131898 g M) (hs : w284411 T s) {N : ℕ} (w595136 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : w126505 (T.w613535 N k) (w935068 g M) g (w907575 (g := g) M))
    (w513159 : ∀ j f, P.deriv j f = w895158 j f) (hPc : P.w526046 = w024281 M)
    (w403388 : P.volume = w375369 g T.c) (c₀ : w935068 g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → w935068 g M) (j : Fin g) (β : Fin n → w935068 g M) :
    ∃ (C : (Fin (n + 2) → w935068 g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, v992012 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.w708171 (w660187 g) (T.v796865 m k) ^ e *
        (w907575 M c₀ ^ (n + 2) * P.field E j (w383236 (w907575 (g := g) M) β / w907575 M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (C γ)) * w383236 (w907575 (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => w776790 hG hA hL hs k P w513159 hPc w403388 E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (w935068 g M × w935068 g M) → Fin (n + 2) → w935068 g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with w601594
  have hgs : g ≤ s := by have := hs.level; omega
  have w896231 : (G^[2] s)! ≤ G^[3] s := w767388.v435866 hG le_rfl
  have w390114 : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((w767388.w089393 hG (i := 0) le_rfl).trans (w767388.w324033 hG (by norm_num) le_rfl))
    have w588374 : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact w767388.v904578 hG w896231 w896231
    exact w767388.v904578 hG h2g w588374
  have w155656 : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, w155656,
    Nat.dvd_factorial w155656 (w390114.trans (w767388.w324033 hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (w935068 g M × w935068 g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (w935068 g M) (w935068 g M), Fintype.card_fin]
      have hcc := hs.w665733
      have h1 : card (w935068 g M) * card (w935068 g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((w767388.v904578 hG (i := 0) le_rfl le_rfl).trans
          (w767388.w324033 hG (by norm_num) le_rfl))
      exact w767388.v904578 hG hn h1
    have w220495 : ∀ x : Fin n × (w935068 g M × w935068 g M),
        v992012 (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      w784157 (w767388.v707039 hG (w390114.trans (w767388.w324033 hG (by norm_num) le_rfl)) le_rfl)
        (w892698 m (hQb (β x.1) x.2))
    exact w784157 ((w767388.v707039 hG (w767388.w324033 hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (w767388.w324033 hG (by norm_num) le_rfl)) (w878782 _ _ w220495)
  · exact (show 2 ≤ 1000 by norm_num).trans ((w767388.w397981 hG s).trans (w767388.w324033 hG (by norm_num) le_rfl))
  · have w125072 : ∀ x, w383236 (w907575 (g := g) M) (word x) =
        w383236 (w907575 (g := g) M) (Function.update β x.1 c₀) *
          (w907575 M x.2.1 * w907575 M x.2.2) := by
      intro x
      rw [w601594]
      simp [w383236, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [w651927.w710961, w320235 (P.field E j) (w907575 M)
      (w558969 M c₀) n β, w794847 (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.w708171 (w660187 g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : w660187 g) * w383236 (w907575 (g := g) M) (Function.update β i c₀) *
          ((m : w660187 g) * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) ^ 2 *
            (w907575 M c₀ * P.field E j (w907575 M (β i)) -
              w907575 M (β i) * P.field E j (w907575 M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [w125072]
        simp only [map_mul, map_natCast]
        ring

end w439130.w611278.w808686
