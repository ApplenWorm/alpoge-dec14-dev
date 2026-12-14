import P.M99972
import P.M17358
import P.M02492
import P.M93964
import P.M83947

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.H.F
open MvPolynomial W W.w438850 A V K
open w703024 (w048350)
open w810138.F (w340002)
theorem w194002 (e c : ℕ) (rel : w399838.w447439.w236842 (fun h : w243048 => h e) c) : w399838.w447439.w236842 (fun _ : True => v537254 e) c := by
  intro κ Λ _ _ ω j Y k k' a p h b l w450000 kY hi hr hd w537118 w582664 w277002 p0 hx H
  obtain ⟨M, m1, w066881, w894543⟩ := w033074 (Δ := v231836 e (Fintype.card κ) Y) hi hd (by
    simpa only [w283190, v231836, Nat.cast_id] using v201174 _ ω hr (wt := 1) (p := fun o => v930430 (b o)) fun o => w730310 ((w582664 o).1.trans (mul_one Y).ge)) w277002 p0 hx H
  have hM : ∀ t, ∑ i, |(M t i : ℝ)| ≤ Real.exp (w747348 e (Fintype.card κ) Y : ℕ) := fun t => by
    have := m1 t
    rw [w747348]
    simp only [Nat.cast_id]
    generalize (e + 1) * (v231836 e (Fintype.card κ) Y * (e + 1) ^ e * 1) = δ at this ⊢
    rw [Nat.cast_mul, Real.exp_nat_mul]
    refine (show _ ≤ ((2 * (δ + 1) : ℕ) : ℝ) ^ Fintype.card (Option Λ) by exact_mod_cast this).trans ((pow_le_pow_right₀ (by
      exact_mod_cast (by omega : 1 ≤ 2 * (δ + 1))) l).trans ?_)
    gcongr
    linarith [Real.add_one_le_exp (2 * (δ + 1) : ℕ)]
  let q : Option (Fin (e + 1)) → MvPolynomial κ ℂ := fun o => o.elim (v930430 a) (w384715 M fun i => v930430 (b i))
  have hq : (fun v o => eval v (q o)) = fun v (o : Option _) => o.elim (w337609 v a) (w384715 M fun i => w337609 v (b i)) := by
    funext v o; cases o <;> simp only [q, Option.elim, w880139, w283190]
  have w627172 : ∀ o, (q o).totalDegree ≤ Y * w788783 k o := fun o => by
    cases o
    exacts [w730310 (w537118.1.trans (Nat.le_mul_of_pos_right Y w450000)), w587055 M (fun i => w730310 ((w582664 i).1.trans (mul_one Y).ge)) _]
  have w674330 := w403806 ω (w788783 k) q
  have w399631 := v201174 _ ω hr w627172
  rw [hq] at w674330 w399631
  obtain ⟨d, d0, d1, w485701⟩ := rel _ _ (w859874 ω) (w337609 · a) (fun v => w384715 M fun i => w337609 v (b i)) k (v231836 e (Fintype.card κ) Y)
    ((w747348 e (Fintype.card κ) Y : ℕ) + (Y + Y * (Y + Y * (w779923 e (Fintype.card κ) c Y : ℕ) + 1))) (by positivity)
    ⟨w674330, w399631, {v ∈ w859874 ω | ∃ n : Fin e → ℕ, (∀ i, n i ≤ w779923 e (Fintype.card κ) c Y) ∧ v ∘ j = fun i => (n i : ℂ)},
      fun _ m => m.1, fun v ⟨m, n, n1, w570428⟩ => ⟨1, one_ne_zero, fun o => by
        rw [one_pow, one_mul]
        cases o
        exacts [w249835.mono (w525928 hd Y.cast_nonneg m n1 w570428 w537118) (le_add_of_nonneg_left (Nat.cast_nonneg _)),
          w249835.v957874 _ _ _ (fun i _ => w525928 hd Y.cast_nonneg m n1 w570428 (w582664 i)) (hM _)]⟩, fun J w446294 P hP z => by
        simp only [← congrFun hq, ← w750584] at z ⊢
        exact w345994 (w069986 hi hd) (w450000.trans_le kY) hr (w250676 w627172 hP) fun v m n n1 w570428 => z v ⟨m, n, fun i => (n1 i).trans
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (w446294.trans (by gcongr)))), w570428⟩⟩ ⟨id, w066881⟩ w894543
  obtain ⟨d2, d3⟩ := w954638 w485701 (w772659 ω)
  clear w485701 rel w399631 m1
  rw [w236842]
  generalize w747348 e (Fintype.card κ) Y = w971503 at *
  generalize w779923 e (Fintype.card κ) c Y = G at *
  generalize v231836 e (Fintype.card κ) Y = Δ at *
  rw [Fintype.card_fin] at d1 d3
  push_cast at d1 d3 ⊢
  refine ⟨d, d0, w249835.mono d1 (le_add_of_le_of_nonneg (by gcongr) (by positivity)), fun O ρ r => d2 O ρ fun t => ?_, fun φ => (d3 φ).trans ?_⟩
  · rw [w384715, Finset.mul_sum]
    exact sum_mem fun i _ => mul_left_comm ρ _ _ ▸ mul_mem (intCast_mem O _) (r i)
  have : ‖φ ∘ w384715 M fun i => w337609 ω (b i)‖ ≤ Real.exp w971503 * ‖φ ∘ fun i => w337609 ω (b i)‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => by
    rw [Function.comp_apply, w880139]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))))
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (φ ∘ fun i => w337609 ω (b i)) i) (abs_nonneg _)
  rw [Real.exp_add, mul_assoc, Real.exp_nat_mul]
  refine mul_le_mul (by gcongr) ((pow_le_pow_left₀ (norm_nonneg _) this k).trans ?_) (by positivity) (by positivity)
  rw [mul_pow]
  gcongr
  exact Real.one_le_exp w971503.cast_nonneg
theorem w164506 {e n c c' : ℕ} (core : w399838.w447439.w236842 (fun _ : True => v537254 e) c) (hc : ∀ r ≤ n, w399838.w447439.w497977 c' fun x => x * w236842 e r c (x * (x * x + x * x))) :
    w399838.w447439.w236842 (fun h : w964849 => h e n) (2 * c') := by
  classical
  intro κ Λ _ _ ω j Q k k' B a a' p h b b' ln w082622 w634411 _ w858269 hi hr w537118 sa' a0 p0 w582664 hx H
  obtain ⟨Y, w223984, y2, w501625⟩ : ∃ Y : ℕ, Q + 1 ≤ Y ∧ B ≤ Y ∧ (Y : ℝ) + 2 ≤ (Q + B + 2) ^ 2 := ⟨Q + 1 + ⌊B⌋₊, by omega, by
    push_cast; linarith [Nat.lt_floor_add_one B, Q.cast_nonneg (α := ℝ)], by
    push_cast; nlinarith [Nat.floor_le w858269, Q.cast_nonneg (α := ℝ)]⟩
  have w369714 : Fintype.card (Option Λ) ≤ Y := by rw [Fintype.card_option]; omega
  let m : Option Λ → MvPolynomial κ w048350 := fun o => o.elim a' b'
  let E (f : MvPolynomial κ w048350) (o : Option Λ) := ∏ i, Function.update m o f i
  let ν : Option Λ → MvPolynomial κ w048350 := fun o => o.elim a' b
  let β (v : κ → ℂ) (o : Option Λ) := o.elim 1 fun l => w337609 v (b l) / w337609 v (b' l)
  have w392112 : ∀ f o, w117227 B Q f → w117227 (Y * Y : ℕ) (Y * Y) (E f o) := fun f o s => w117227.mono (w117227.v227210 (B := B) (Q := Q) fun i => by
    rcases eq_or_ne i o with rfl | q
    · rwa [Function.update_self]
    · rw [Function.update_of_ne q]; cases i; exacts [sa', (w582664 _).2.1]) (by push_cast; gcongr; exact w369714) (by gcongr; exacts [w369714, by omega])
  have w384013 : ∀ o, w117227 B Q (ν o) := fun o => by cases o; exacts [sa', (w582664 _).1]
  have e0 : E a' none = ∏ i, m i := congrArg Finset.univ.prod (Function.update_eq_self none m)
  have w038366 : ∀ v f o, w337609 v (m o) ≠ 0 → w337609 v (E f o) = w337609 v (E a' none) * (w337609 v f / w337609 v (m o)) := fun v f o q => by
    rw [e0, ← Finset.mul_prod_erase _ m (Finset.mem_univ o), show E f o = _ from Finset.prod_update_of_mem (Finset.mem_univ o) m f,
      Finset.sdiff_singleton_eq_erase, map_mul, map_mul]
    field_simp
  have nz : ∀ v, w337609 v (E a' none * E a' none) ≠ 0 ↔ ∀ o, w337609 v (m o) ≠ 0 := fun v => by
    rw [map_mul, mul_self_ne_zero, e0, map_prod, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, true_imp_iff]
  have w779527 : ∀ v, (∀ o, w337609 v (m o) ≠ 0) → ∀ o, w337609 v (E (ν o) o * E a' none) = w337609 v (E a' none * E a' none) * β v o ∧
      w337609 v (E a none * E (ν o) o * (E a' none * E a' none) ^ k) = w337609 v (E a' none * E a' none) ^ (k + 1) * (w337609 v a / w337609 v a' * β v o) :=
    fun v q o => by
      have : w337609 v (ν o) / w337609 v (m o) = β v o := by cases o; exacts [div_self (q none), rfl]
      simp only [map_mul, map_pow, w038366 v (ν o) o (q o), w038366 v a none (q none), this]
      exact ⟨by ring, by simp only [m, Option.elim]; ring⟩
  have mω : ∀ o, w337609 ω (m o) ≠ 0 := fun o => by cases o; exacts [a0, (w582664 _).2.2]
  have le : Y * Y + Y * Y ≤ Y * (Y * Y + Y * Y) := Nat.le_mul_of_pos_left _ (by omega)
  have w702372 : Y ≤ Y * (Y * Y + Y * Y) := ((Nat.le_mul_self Y).trans (Nat.le_add_left _ _)).trans le
  have l1 : Y * Y + Y * Y + k * (Y * Y + Y * Y) ≤ Y * (Y * Y + Y * Y) := by rw [← one_add_mul]; gcongr; omega
  choose d d0 d1 d2 using fun o => core κ Λ ω j _ (k + 1) k' (E a none * E (ν o) o * (E a' none * E a' none) ^ k) p h
    (fun o => E (ν o) o * E a' none) (w369714.trans w702372) k.succ_pos (by omega) hi
    (fun o => let ⟨R, r1, r2, w080042, w773159⟩ := (hr o).1; ⟨R, r1, by omega, fun m => ⟨(w080042 m).1.trans (by omega), (w080042 m).2⟩, w773159⟩)
    (fun o => let ⟨P, p1, p2, w042049⟩ := (hr o).2; ⟨P, p1, p2, fun σ v t q => (w042049 σ v t q).trans (by
      gcongr; exacts [y2.trans (Nat.cast_le.2 w702372), le_add_of_nonneg_right (norm_nonneg _), by omega])⟩)
    (w117227.mono (w117227.mul (w117227.mul (w392112 _ _ w537118) (w392112 _ _ (w384013 o))) (by
      simpa only [Finset.prod_const, Finset.card_range] using w117227.v227210 (s := .range k) fun _ => w117227.mul (w392112 _ none sa') (w392112 _ none sa')))
      (by exact_mod_cast l1) l1) (fun o => w117227.mono (w117227.mul (w392112 _ _ (w384013 o)) (w392112 _ _ sa')) (by exact_mod_cast le) le)
    ((nz ω).2 mω) p0 (fun i => by
      obtain ⟨l, l', w087246, w105579⟩ := hx i
      refine ⟨some l, some l', ?_⟩
      rw [map_sub, map_mul _ _ (X _), map_sub, eval₂Hom_X', (w779527 ω mω _).1, (w779527 ω mω _).1]
      exact ⟨mul_ne_zero ((nz ω).2 mω) (div_ne_zero w087246 (mω (some l'))), by rw [← mul_sub, mul_assoc, sub_eq_zero]; exact congrArg _ w105579⟩)
    fun N₀ => by
      obtain ⟨N, n, K, K0, H⟩ := H N₀
      refine ⟨N, n, K, K0, fun v mv q q' ρ r => ?_⟩
      replace q : w337609 v (E a' none * E a' none) ≠ 0 := q
      have w087246 := (nz v).1 q
      replace r : ∀ l, ‖β v l‖ ≤ ρ := fun l => mul_div_cancel_left₀ (β v l) q ▸ (w779527 v w087246 l).1 ▸ r l
      have := H v mv (w087246 none) q' ρ (norm_one.ge.trans (r none)) fun l => ⟨w087246 (some l), r (some l)⟩
      simp only [show ν none = a' from rfl]
      rw [(w779527 v w087246 o).2, mul_div_cancel_left₀ _ (pow_ne_zero _ q), norm_mul, mul_pow, mul_right_comm]
      exact (mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) (r o) N) (by positivity) ((by positivity : _ ≤ _).trans this)).trans_eq (by ring)
  simp only [(w779527 ω mω _).1, (w779527 ω mω _).2] at d2
  have : (Fintype.card (Option Λ) : ℝ) * (w236842 e (Fintype.card κ) c (Y * (Y * Y + Y * Y)) : ℕ) ≤ (Q + B + 2) ^ (2 * c') := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w369714) (Nat.cast_nonneg _)).trans (Eq.trans_le (by simp [w236842, w779923, w747348, v231836])
      ((le_abs_self _).trans ((hc _ ln Y Y.cast_nonneg).trans ?_)))
    rw [pow_mul]; gcongr
  exact ⟨∏ o, d o, Finset.prod_ne_zero_iff.2 fun o _ => d0 o, w249835.mono (w249835.v227210 _ d _ fun o _ => d1 o) (by simpa using this),
    Le.mono (v105279 ((nz ω).2 mω) rfl d1 d2) this⟩
theorem w698867 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e r c : ℕ} (_ : e ≤ w608293) (_ : r ≤ w608293) (_ : c ≤ w399838.A 5 w608293) : w399838.w447439.w497977 (w399838.A 40 w608293) fun x => x * w236842 e r c (x * (x * x + x * x)) := by
  simp only [w236842, w779923, w747348, v231836]
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_›
theorem w140583 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e n : ℕ} (a : e ≤ w608293) (b : n ≤ w608293) : ∃ c ≤ w399838.A 41 w608293, w399838.w447439.w236842 (fun h : w964849 => h e n) c :=
  let ⟨c, l, h⟩ := w552987 w774495 a
  ⟨_, w399838.w693945.v665522 w774495 (w399838.w693945.w220534 w774495 (by decide)) le_rfl, w164506 (w194002 e c h) fun _ t => w698867 w774495 a (t.trans b) l⟩
end w581521.w632733.H.F
namespace w581521.w632733.H.F
open MvPolynomial W W.w438850 A V K
open w810138.F (w340002)
theorem w560579 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w159904 : w363655) {n : ℕ} (_ : n ≤ w608293) : ∃ c ≤ w399838.A 5 w608293, w399838.w447439.w236842 (fun h : w846414 => h n) c := ⟨1 + n ^ 2 + n + n * n + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun D r M w z Δ hn hM E A M' k a y w379032 M0 d f v => by
  obtain ⟨β, hβ⟩ := (w159904 D).1
  obtain ⟨cd, c⟩ := ex w159904 hβ
  have S : w886607 M' w z (w788783 k) (fun y (o : Option _) => o.elim (a y) (z y)) some := ⟨fun o => by
    cases o; exacts [f, (mul_one w).symm ▸ w414554 (E.w357546 _) d], fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨m, l, H, h1, -, h2, -⟩ := c.v182749 E S (v957260 E M0 E.pos.2.2.2.1 S.w357546 le_rfl) (w628545 E M0 S w379032) (k := k) (isWeightedHomogeneous_X ℂ _ none)
  refine w761550 h1 (by simpa only [eval_X, Option.elim_none] using h2) v ((Nat.mul_le_mul_right _ l).trans ?_)
  have h1 : v426578 D ≤ n := (Nat.div_le_self _ _).trans ((Matrix.rank_le_width _).trans hn)
  have h2 := E.pos.2.2.2.2
  generalize v426578 D = e at h1 ⊢
  have p : ∀ {a i j}, a ≤ Δ + M' + k + 2 → i ≤ j → a ^ i ≤ (Δ + M' + k + 2) ^ j := fun a b =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  simp only [pow_add, pow_one, pow_mul]
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (p (by omega) (by gcongr))) (p (by omega) h1))
    ((Nat.pow_le_pow_right (by omega) h1).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.trans_le (p (by omega) h1)) _))) (by omega)⟩
end w581521.w632733.H.F
namespace w581521.w632733.H
open MvPolynomial W V K Filter
open Sum (inl inr)
open w703024 (w048350)
open w810138.F (w340002)
variable {e Q : ℕ} {κ : Type} [Fintype κ]
theorem w225031 (e n c : ℕ) (fr : w399838.w447439.w236842 (fun h : w964849 => h e (n + e)) c) : w399838.w447439.w236842 (fun h : w964849 => w972570 h e n) c := by
  intro κ _ ω j o o' q Q w B hn h f r Y hX
  obtain ⟨m, m', w464246⟩ := h.w513605
  obtain ⟨w828684, w467260, w858269⟩ := h.num
  let ι : Fin e → κ ⊕ Fin e := fun i => inl (j i)
  let a : MvPolynomial (κ ⊕ Fin e) w048350 := X (inl o) * (∏ i, rename ι (q i)) ^ w
  let a' : MvPolynomial (κ ⊕ Fin e) w048350 := X (inl o') * (∏ i, X (inr i)) ^ w
  let b := fun l : Fin e × (Fin Q ⊕ Fin 2) => rename ι (l.2.elim (fun i : Fin Q => (v156606 l.1 (q l.1)).coeff (Q - i) * q l.1 ^ (Q - i - 1))
    fun _ => q l.1)
  let b' := fun l : Fin e × (Fin Q ⊕ Fin 2) => l.2.elim (fun i : Fin Q => (X (inr l.1) : MvPolynomial (κ ⊕ Fin e) w048350) ^ (Q - i))
    fun c : Fin 2 => X (inr l.1) * (X (ι l.1) - ((c : ℕ) : MvPolynomial (κ ⊕ Fin e) w048350))
  have e1 : ∀ v : κ ⊕ Fin e → ℂ, w337609 v a / w337609 v a' = v (inl o) / v (inl o') * (∏ i, w337609 (v ∘ ι) (q i) / v (inr i)) ^ w := fun v => by
    simp only [a, a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename, Finset.prod_div_distrib, div_pow, mul_div_mul_comm]
  have e2 : ∀ v : κ ⊕ Fin e → ℂ, (∀ i, w337609 (v ∘ ι) (q i) ≠ 0) → ∀ l, w337609 v (b l) / w337609 v (b' l) =
      w249014 q Q (v ∘ ι) (fun i => w337609 (v ∘ ι) (q i) / v (inr i)) l := fun v u ⟨i, l⟩ => by
    obtain l | l := l <;> simp only [b, b', w249014, Sum.elim_inl, Sum.elim_inr, eval₂Hom_rename, w923951]
    · rw [Polynomial.coeff_map, map_mul, map_pow, map_pow, eval₂Hom_X', pow_sub₀ _ (u i) (by omega : 1 ≤ Q - l), div_pow]
      ring
    · simp [div_div]
  have w085608 : ∀ i, f i ≠ 0 := fun i => w535050 ((w923951 (j := i) _ _).trans_ne (h.w455305 i).2.1) ((w702481 _ _ _).trans (r i))
  have u0 : ∀ i, w337609 (ω ∘ j) (q i) / f i ≠ 0 := fun i => div_ne_zero (h.w455305 i).2.1 (w085608 i)
  have x0 : ∀ i (c : Fin 2), ω (j i) - (c : ℕ) ≠ 0 := fun i c z => (h.w455305 i).2.1 ((h.w455305 i).2.2 _ c (sub_eq_zero.1 z))
  have w694113 : (fun i => w337609 (ω ∘ j) (q i) / (w337609 (ω ∘ j) (q i) / f i)) = f := funext fun i => div_div_cancel₀ (h.w455305 i).2.1
  have w277002 : 0 ≤ B + Q := by positivity
  have s0 : ∀ {g : MvPolynomial (κ ⊕ Fin e) w048350} {B' Q'}, w117227 B' Q' g → B' ≤ B + Q → Q' ≤ Q → w116281 (B + Q) Q 1 g := fun u v v' =>
    u.le (by simpa using v) (by simpa using v')
  have s1 : ∀ i : κ ⊕ Fin e, w116281 (B + Q) Q 1 (X i) := fun i => s0 (by simpa using w554536 i 0) w277002 w828684
  have s2 : ∀ i, w116281 (B + Q) Q 1 (rename ι (q i)) := fun i => s0 ((h.w455305 i).1.w876644 ι) (by simp) le_rfl
  have n1 : 1 + e * w ≤ (e + 1) * (Q + 2) ∧ Q + 2 ≤ (e + 1) * (Q + 2) := ⟨by nlinarith, by nlinarith⟩
  have w570428 : e * (Q + 2) ≤ (e + 1) * (Q + 2) := by nlinarith
  generalize (e + 1) * (Q + 2) = n₀ at n1 w570428 hX
  have w074350 : n₀ ≤ n₀ * Q ∧ Q * Q ≤ n₀ * Q := ⟨Nat.le_mul_of_pos_right _ w828684, Nat.mul_le_mul_right _ (by omega)⟩
  have w809400 : B + Q + Q ≤ n₀ * (B + Q) := by
    have : (2 : ℝ) ≤ n₀ := by exact_mod_cast le_add_self.trans n1.2
    nlinarith
  have w888237 := (Nat.le_mul_self Q).trans w074350.2
  have w624511 : ∀ l, w116281 (B + Q) Q n₀ (b l) ∧ w116281 (B + Q) Q n₀ (b' l) ∧ w337609 (Sum.elim ω fun i => w337609 (ω ∘ j) (q i) / f i) (b' l) ≠ 0 := by
    rintro ⟨i, l | l⟩ <;> simp only [b, b', Sum.elim_inl, Sum.elim_inr, map_mul, map_pow, map_sub, map_natCast, eval₂Hom_X']
    exacts [⟨((s0 (((h.w455305 i).1.v156606 _).w876644 ι) le_rfl le_rfl).mul ((s2 i).pow _)).le w277002 (by omega), ((s1 _).pow _).le w277002 (by omega),
      pow_ne_zero _ (u0 i)⟩, ⟨(s2 i).le w277002 (by omega), ((s1 _).mul (s0 (w554536 _ l) w277002 w828684)).le w277002 (by omega), mul_ne_zero (u0 i) (x0 i l)⟩]
  have w033666 := e2 (Sum.elim ω fun i => w337609 (ω ∘ j) (q i) / f i) fun i => (h.w455305 i).2.1
  have w574061 := e1 (Sum.elim ω fun i => w337609 (ω ∘ j) (q i) / f i)
  replace w033666 := fun l => (w033666 l).trans (congrArg (w249014 q Q (ω ∘ j) · l) w694113)
  replace w574061 := w574061.trans (congrArg (fun g : Fin e → ℂ => ω o / ω o' * (∏ i, g i) ^ w) w694113)
  rw [hX, ← w574061, ← funext w033666]
  refine fr _ _ _ ι _ _ (e * m) _ a a' ((∏ i, rename ι (q i)) ^ (m + 1)) (X (inl o') ^ m' * (∏ i, X (inr i)) ^ m * ∏ i, rename ι (q i))
    b b' (by simpa using hn) (by simpa using w570428.trans w074350.1) (by omega) (Nat.succ_pos _) (by positivity) h.ind.1 (Sum.rec (fun o => ⟨w395087 (h.alg o).1 w888237,
      (h.alg o).2.le (by linarith [Q.cast_nonneg (α := ℝ)]) w888237⟩) fun i => (w665467 (h.w455305 i).1 (h.w455305 i).2.1 (r i)).imp (w395087 · w074350.2)
        (·.le w809400 w888237)) (((s1 _).mul ((w798524 _ s2).pow w)).le w277002 (by simpa using n1.1))
    (((s1 _).mul ((w798524 _ fun i => s1 _).pow w)).le w277002 (by simpa using n1.1)) ?_ ?_ w624511 (fun i => ⟨(i, inr 0), (i, inr 1), ?_, ?_⟩)
    fun N₀ => (w464246 N₀).imp fun N ⟨u, K, K0, w464246⟩ => ⟨u, K * (Q + 1) ^ (e * w * N + e * m), by positivity, fun v w573381 v1 v2 ρ r1 r2 => ?_⟩
  · simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X']
    exact mul_ne_zero h.ind.2 (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => u0 i))
  · simp only [map_pow, map_prod, eval₂Hom_rename]
    exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (h.w455305 i).2.1)
  · exact (eval₂Hom_rename _ _ _ _).trans_ne (h.w455305 i).2.1
  · have := x0 i 0
    have := x0 i 1
    simp only [w033666, w249014, ι, Sum.elim_inl, Sum.elim_inr, Function.comp]
    field_simp
    simp
  · rw [e1]
    simp only [a', map_mul, map_pow, map_prod, eval₂Hom_X', eval₂Hom_rename] at v1 v2 ⊢
    have t0 := fun i => Finset.prod_ne_zero_iff.1 (ne_zero_pow m.succ_ne_zero v2) i (Finset.mem_univ i)
    obtain ⟨g, g1, g2⟩ := w464246 (v ∘ inl) (w163892.2 fun R z => (aeval_rename _ _ R).symm.trans (w163892.1 w573381 _
      ((aeval_rename _ _ R).trans z))) (left_ne_zero_of_mul v1) t0
    have w731638 : ‖∏ i, w337609 (v ∘ ι) (q i) / v (inr i)‖ ≤ ((Q + 1) * ρ) ^ e * ‖∏ i, g i‖ := by
      rw [norm_prod, norm_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      have c0 := (w923951 (j := i) _ _).trans_ne (t0 i)
      have c1 := (w702481 _ _ _).trans (g1 i)
      have := w941637.v485831 _ _ _ Q ρ _ (zero_le_one.trans r1) (fun l _ => l.2) (fun l _ => ((congrArg norm (e2 v t0 (i, inl l))).ge.trans
        (r2 (i, inl l)).2).trans (le_self_pow₀ r1 (Nat.sub_ne_zero_of_lt l.2))) (v952861 c0 (Polynomial.natDegree_map_le.trans
          (w938581.1.trans (h.w455305 i).1.1)) c1 (w337609 (v ∘ ι) (q i) / v (inr i)))
      rwa [norm_div _ (g i), div_le_iff₀ (norm_pos_iff.2 (w535050 c0 c1)), Finset.card_fin] at this
    have w969539 : ∏ i, w337609 (v ∘ ι) (q i) = (∏ i, w337609 (v ∘ ι) (q i) / v (inr i)) * ∏ i, v (inr i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (div_mul_cancel₀ _ (left_ne_zero_of_mul (by simpa [b'] using (r2 (i, inr 0)).1 :
        v (inr i) * v (ι i) ≠ 0))).symm
    exact w617646 r1 K0 g2 w731638 w969539
end w581521.w632733.H
namespace w581521.w632733.H.Y
open MvPolynomial W K Filter
open w703024 (w048350)
theorem w370854 {e n c c' : ℕ} (h1 : w399838.w447439.w236842 (fun h : w964849 => w972570 h e n) c) (h2 : w399838.w447439.w497977 c' fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x) :
    w399838.w447439.w236842 (fun h : w062234 => h e n) c' := by
  intro κ _ ω j o o' q Q w B hn h
  obtain ⟨w828684, w467260, w858269⟩ := h.num
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = _ := ⟨_, rfl⟩
  choose! d d0 hd le using fun f r => h1 κ ω j o o' q Q w B hn h f r X hX
  have w214124 : 0 ≤ X := hX ▸ by positivity
  have w236842 : (Q ^ e : ℕ) * X + X + (e * w + 1 : ℕ) * (Q : ℝ) ≤ (Q + B + 2) ^ c' := by
    refine le_trans ?_ ((le_abs_self _).trans (h2 _ (by positivity)))
    have a : (Q : ℝ) ≤ Q + B := le_add_of_nonneg_right w858269
    have a' : (w : ℝ) ≤ Q + B := (Nat.cast_le.2 w467260).trans a
    rw [hX, add_comm B]
    push_cast
    gcongr
  have n0 := fun i => (h.w455305 i).2.1
  have n1 := fun i => (h.w455305 i).1.1
  have w570428 := fun i => (h.w455305 i).2.2
  clear h h1 hX
  generalize ω ∘ j = x at *
  have w074350 : ∀ i (c : Fin 2), (c : ℕ) - x i ∈ (w504903 q x i).roots := fun i c => (w318431 (n0 i)).2 (w570428 i _ c (by simp))
  let F := Fintype.piFinset fun i => (w504903 q x i).roots.toFinset
  have mF : ∀ f, f ∈ F ↔ w022185 q x f := fun f => Fintype.mem_piFinset.trans (forall_congr' fun i => Multiset.mem_toFinset.trans (w318431 (n0 i)))
  have hz : ∀ s ⊆ F, w134706 ((Q ^ e : ℕ) * X) (∏ f ∈ s, d f) := fun s l => (w774128 s fun f m => hd f ((mF f).1 (l m))).imp_right fun u σ =>
    (u σ).trans (by
      gcongr
      exact (Finset.card_le_card l).trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ =>
        (w995410 i).trans (n1 i)).trans_eq (by simp))))
  have sp : ∀ f ∈ F, (∏ f ∈ F, d f) * (ω o / ω o') * (∏ i, f i) ^ w = (∏ f ∈ F.erase f, d f) * (d f * (ω o / ω o' * (∏ i, f i) ^ w)) :=
    fun f m => by rw [← F.prod_erase_mul d m]; ring
  have w571971 : ∀ (a : ℂ) i (c : Fin 2), a / (x i - (c : ℕ)) = -(a / ((c : ℕ) - x i)) := fun a i c => by rw [← neg_sub, div_neg]
  refine ⟨∏ f ∈ F, d f, Finset.prod_ne_zero_iff.2 fun f m => d0 f ((mF f).1 m), (hz F le_rfl).imp_right fun u σ => (u σ).trans
    (Real.exp_le_exp.2 (le_trans (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)) w236842)), fun O => ?_, fun φ => ?_⟩
  · choose f m k using fun i => (w504903 q x i).roots.toFinset.exists_min_image O.valuation ⟨_, Multiset.mem_toFinset.2 (w074350 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (w504903 q x i).roots, f i / r ∈ O := fun i r u => (O.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) zero_le)
    refine ⟨f, (mF f).1 m, sp f m ▸ mul_mem (w708526 (hz _ (F.erase_subset f)) O) ?_⟩
    refine (by simpa only [one_pow, one_mul] using ·) ((le f ((mF f).1 m)).1 O 1 ?_)
    rintro (_ | ⟨i, l | l⟩) <;> rw [one_mul]
    exacts [one_mem O, w338520 (O := O.toSubring) (w283281 (n0 i)) (k i) _, (congrArg (· ∈ O) (w571971 _ i l)).mpr (neg_mem (k i _ (w074350 i l)))]
  · choose f m k using fun i => (w504903 q x i).roots.toFinset.exists_min_image (‖φ ·‖) ⟨_, Multiset.mem_toFinset.2 (w074350 i 0)⟩
    replace m := Fintype.mem_piFinset.2 m
    have k : ∀ i, ∀ r ∈ (w504903 q x i).roots, ‖φ (f i / r)‖ ≤ 1 := fun i r u => by
      rw [map_div₀, norm_div]; exact div_le_one_of_le₀ (k i r (Multiset.mem_toFinset.2 u)) (norm_nonneg _)
    refine ⟨f, (mF f).1 m, le_trans ?_ (Real.exp_le_exp.2 w236842)⟩
    have t : (2 : ℝ) ^ Q ≤ Real.exp Q := by
      rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) Q
    have t' : 1 ≤ Real.exp Q := Real.one_le_exp (by positivity)
    rw [sp f m, map_mul, norm_mul, add_assoc, Real.exp_add, Real.exp_add, Real.exp_nat_mul (Q : ℝ)]
    refine mul_le_mul ((hz _ (F.erase_subset f)).2 φ) (((le f ((mF f).1 m)).2 φ).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 ?_
    rintro (_ | ⟨i, l | l⟩)
    exacts [by simpa using t', (w280611 (w283281 (n0 i)) ((w227028 i).trans (n1 i)) φ (k i) _).trans t,
      (congrArg (‖φ ·‖) (w571971 _ i l)).trans_le (by rw [map_neg, norm_neg]; exact (k i _ (w074350 i l)).trans t')]
theorem w436395 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e c : ℕ} (_ : e ≤ w608293) (_ : c ≤ w399838.A 42 w608293) : w399838.w447439.w497977 (w399838.A 60 w608293) fun x => x ^ e * ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c +
      ((e + 1) * (x + 2) * x + (e + 1) * (x + 2) * x + 2) ^ c + (e * x + 1) * x := by
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_›
theorem w424143 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e n : ℕ} (a : e ≤ w608293) (b : n ≤ w608293) : ∃ c ≤ w399838.A 60 w608293, w399838.w447439.w236842 (fun h : w062234 => h e n) c :=
  let ⟨c, l, h⟩ := F.w140583 (w399838.w693945.w641148 (j := 1) w774495) (w399838.w693945.v381367 a) (w399838.w693945.ad (j := 0) w774495 b a)
  ⟨_, le_rfl, w370854 (w225031 e n c h) (w436395 w774495 a (l.trans_eq w399838.w693945.w400815))⟩
end w581521.w632733.H.Y
namespace w581521.w632733.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open w703024 (w048350)
open w810138.F (w340002)
theorem w378279 {e c c₁ c₂ : ℕ} (ar : w399838.w447439.w236842 (fun h : w445754 => h e) c₁) (rk : w399838.w447439.w236842 (fun h : w471454 => h e) c₂) (hc : w399838.w447439.w497977 c fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e) :
    w806778 e c := by
  classical
  intro n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd w733344 w269440 h₀ w553964
  obtain ⟨E, _, m, l⟩ := w072863 d E₀ hF hb fd w733344 w269440
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (v156606 j (q j)).map (w337609 x) ≠ 0 := fun j y => (h j).2.1 ((w923951 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have w022064 : ∀ j f, ((v156606 j (q j)).map (w337609 x)).eval f = 0 → w816339 Q x f := fun j f =>
    w272860 (z j) (w938581.1.trans (h j).1) fun n => (w938581.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := w553964.1 O
    obtain ⟨ε, -, y⟩ := w881442 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (v791119 d E l (fun j => m _ (h₀ j).1)
        (w022064 j _ ((w702481 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, v231836]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((v156606 j (q j)).map (w337609 x)).roots.toFinset
  refine (w072617 (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (w938581.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => w395087 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      w395087 (w022064 j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := w553964.2 φ
  obtain ⟨ε, e1, y⟩ := w881442 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((w702481 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * v231836 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * v231836 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have w087246 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr
theorem w253515 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {e c₁ c₂ : ℕ} (_ : e ≤ w608293) (_ : c₁ ≤ w399838.A 3 w608293) (_ : c₂ ≤ w399838.A 3 w608293) : w399838.w447439.w497977 (w399838.A 20 w608293) fun x => e.factorial * (((x + 2) ^ c₂ + 2 * (e * (e * x)) + 2) ^ c₁) ^ e := by
  repeat' first | (with_reducible first | apply w399838.w447439.v180813 w774495 | apply w399838.w447439.pm w774495 | apply w399838.w447439.w857491 w774495 | exact w399838.w447439.w835813 w774495 | exact w399838.w447439.v527400 w774495 | exact w399838.w447439.v638756 w774495 | apply w399838.w447439.w153357 w774495 | apply w399838.w693945.w249014 w774495) | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_›
theorem w480746 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (tb : w395854) {e : ℕ} (a : e ≤ w608293) : ∃ c ≤ w399838.A 20 w608293, w806778 e c :=
  let ⟨_, l, h⟩ := w004738.w132989 w774495 tb a
  let ⟨_, l', h'⟩ := w650980.w928638 w774495 a
  ⟨_, le_rfl, w378279 h h' (w253515 w774495 a l l')⟩
end w581521.w632733.H.Y
