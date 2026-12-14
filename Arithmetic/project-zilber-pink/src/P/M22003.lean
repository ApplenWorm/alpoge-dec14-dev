import P.M29571
import P.M02356
import P.M35809
import P.M18742
import P.M00290

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval rename)
open w299695 (w524132 E w731930 Le v791119 w938564 w633640 up w579519)
open w228282.w642562 (w870640 ht w909225 w654877 w892880 w317680 v974390 v720774 w022064 v261831 v019152)
open w228282.w642562.w231710
open w056784.H (w558988 v337716 w716885 w445875 w808888 w165809 w238945 w457733 w763814)
variable {g r M : ℕ}

theorem w948226 {𝔲 : w228282.Sub r} {ι : Type} (s : Finset ι) {χ : w570889 r → ℤ} {e : ι → w570889 r → ℤ} (n : ℤ) (a : ι → ℤ) (h : w728383 𝔲 χ)
    (he : ∀ i, w728383 𝔲 (e i)) : w728383 𝔲 fun o => n * χ o - ∑ i ∈ s, a i * e i o := by
  refine ⟨?_, fun S hS => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.1, (he _).1, mul_zero, Finset.sum_const_zero, sub_zero]
  · push_cast
    simp only [sub_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp only [← Finset.mul_sum, h.2 S hS, (he _).2 S hS, mul_zero, Finset.sum_const_zero, sub_zero]
theorem w028405 {σ : Type} {N : ℕ} {f : MvPolynomial σ ℚ} {P : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f) (z : σ → ℂ) : aeval z P = 0 ↔ aeval z f = 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, h, map_mul, map_pow, map_ofNat]
  exact mul_eq_zero_iff_left (pow_ne_zero _ two_ne_zero)
theorem w618557 {R μ n : ℕ} (w595790 : w524132 R) (hg : g ≤ R) (hr : r ≤ R) (hM : M ≤ R) (hμ : μ ≤ R) (hn : n ≤ R) (T : w300491 (g + r)) :
    2 * Fintype.card (w217210 M T × (w247873 g r M ⊕ w892880 r ⊕ Fin n)) + Fintype.card (Fin μ ⊕ w550987 g r M (w892880 r ⊕ Fin n)) ≤ E 11 R ∧
    w731930 5 R ≤ E 11 R ∧ 2 * w731930 2 R ≤ E 11 R ∧ E 10 R ≤ E 11 R ∧ Fintype.card (w247873 g r M × w247873 g r M) * (4 * (E 3 (E 11 R) *
      (Fintype.card (Option (Fin 4 × w529675 g M)) * E 20 R + 1))) ≤ E 30 R := by
  classical
  have a : Le 5 R (w731930 5 R) := fun _ => le_rfl
  have b : Le 2 R (w731930 2 R) := fun _ => le_rfl
  have c : E 3 (E 11 R) ≤ E 20 R := by rw [w579519]; exact up le_rfl
  have d := le_refl (E 20 R)
  generalize E 3 (E 11 R) = x at c
  refine ⟨v791119 (k := 10) w595790 ?_, up (w938564 w595790 a.mono), up (w938564 w595790 (Le.mul Le.v952775 b).mono), up le_rfl,
    up (v791119 (k := 20) w595790 ?_)⟩ <;>
  repeat' first | (apply Le.v514491; with_reducible assumption) | (apply Le.v570375; with_reducible assumption) | (apply Le.v458496; decide) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.w581959 | apply Le.w254598 | apply Le.w718084 | apply Le.w953080 | apply Le.w521442 | apply Le.w350092)

attribute [local irreducible] w299695.E w299695.w731930 in
theorem top (h0 : v019152) (w841755 : w701186) (go : w928204 7) (w689993 : w716885) (w324956 : w445875) (w177334 : w808888) (w344779 : w165809) (par : w238945) (w217679 : w457733)
    (inv : w763814) (tan : w067418) : w424917 := by
  classical
  rintro core g M lv r 𝔲 D R w785716 μ hμ 𝒢 pr k k₁ _ _ a T w591753 y t w973183 rk w715738 ⟨s, c, w747348, w583709, w462446⟩ w173738 wt
  have hT : T ∈ w982834 g r := w715738.1
  have w202300 : M ≤ R := (w633640 95 M).trans w785716.1.1
  have w595790 : w524132 R := lv.w744622.mono w202300
  have w011638 : g ≤ R := (Nat.le_add_right g r).trans w785716.1.2
  have rR : r ≤ R := (Nat.le_add_left r g).trans w785716.1.2
  have h4 : 4 ∣ M := lv.v177035 (by norm_num) (le_trans (by norm_num) ((v080436.w641148 g).E 7))
  obtain ⟨c₀, nm⟩ : ∃ c₀ : w217210 M T, ∀ m ∈ s, w228282.co M T (some m, c₀.1 (some m)) = w228282.co M T (none, c₀.1 none) := by
    obtain ⟨_, 𝒯, hg⟩ := go g M lv
    choose c' hc' using ((w841755 g r M _ 𝒯 hg).off T hT).2
    refine ⟨⟨fun o => if w228282.co M T (o, c o) = 0 then c' o else c o, fun o => ?_⟩, fun m hm => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg w583709, if_neg ((w462446 m hm).trans_ne w583709), w462446 m hm]
  obtain ⟨f1, f2, w207706, w816711, w337210⟩ := w618557 w595790 w011638 rR w202300 hμ w785716.2.1 T
  obtain ⟨n, e₁, n0, nb, he₁, w145165⟩ := w344779 r R 𝔲 s w595790 rR w785716.2.2.2 w747348
  obtain ⟨e₂, he₂, par⟩ := par g r M 𝔲 D R w595790 w785716 μ 𝒢 c₀.1 pr
  have pp : ∀ χ, w728383 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun m => (he₁ m).1, fun i => (he₂ i).1⟩
  have w919495 := fun c => w450894 (fun e => inv g M lv r 𝔲 D R w785716 T hT k e w973183 rk) c pp
  have cn := w521492 (M := M) hT.1
  obtain ⟨x, hx⟩ : ∃ x : w217210 M T × (w247873 g r M ⊕ w892880 r ⊕ Fin D.n) → k, ∀ c j, (x (c, j) : ℂ) = w902116 c.1 (Sum.elim e₁ e₂) T j :=
    ⟨fun j => ⟨_, w919495 j.1.1 j.2⟩, fun _ _ => rfl⟩
  have w872534 : ∀ b, (x (c₀, .inl (none, b)) : ℂ) = v455516 M (c₀.1 none) (v918804 T) b := fun b => by
    rw [hx, w902116, Sum.elim_inl, cn, cn, v455516]
  have gt : ∀ (c : w217210 M T) o b, (x (c, .inl (o, b)) : ℂ) = w317680 M (v918804 T) b (w226452 T o) / w317680 M (v918804 T) (c.1 o) (w226452 T o) :=
    fun c o b => (hx c _).trans (show w228282.co M T (o, b) / w228282.co M T (o, c.1 o) = _ by
      rw [w210605 hT.1 o b, w210605 hT.1 o (c.1 o), mul_div_mul_right _ _ (w994896.w714227 _)])
  have om : ∀ (v : AbsoluteValue k ℝ) E' (c : w217210 M T) o, w650785 v E' → v 2⁻¹ ≤ E' →
      (∀ b, v (x (c₀, .inl (none, b))) ≤ E' ∧ v (x (c₀, .inl (none, b)))⁻¹ ≤ E') → (∀ p, v (x (c, .inl p)) ≤ 1) →
      ∃ A : w529675 g M → w529675 g M → k, (∀ a b, v (A a b) ≤ E' ^ E 11 R) ∧
        ∀ w b, v974390 M (v918804 T) (c₀.1 none) 0 w b = ∑ a, A b a * v974390 M (v918804 T) (c.1 o) (w226452 T o) w a :=
    fun v E' c o a1 a2 a3 w560602 => (w177334 g M R h4 lv.1 w595790 w011638 w202300 _ hT.2 k (c₀.1 none) (c.1 o) (w226452 T o)
      (fun b => x (c₀, .inl (none, b))) (fun b => x (c, .inl (o, b))) v E' w973183 (cn _ ▸ c₀.2 none)
      (left_ne_zero_of_mul (w210605 (M := M) hT.1 o _ ▸ c.2 o)) a1 a2 fun b => ⟨w872534 b, gt c o b, w560602 _, a3 b⟩).imp
      fun A h => ⟨fun a b => (h.1 a b).trans (pow_le_pow_right₀ a1.1 f2), h.2⟩
  obtain ⟨v, v1, v2⟩ := triv k
  choose A _ hA using fun o => om v 1 c₀ o ⟨le_rfl, Real.exp_zero ▸ v2⟩ (v1 _) (fun _ => ⟨v1 _, v1 _⟩) fun _ => v1 _
  obtain ⟨𝒟, W, sq, w636601⟩ := w324956 g M R h4 lv.1 w595790 w011638 w202300 {c | w814753 M (v918804 T) c = 0} (c₀.1 none)
  have ok : w632472.v364617 ⟨T, c₀, Sum.elim e₁ e₂, 𝒟, W, a, ⟨_, w973183⟩, fun b => x (c₀, .inl (none, b)), x, A, v261831 M 𝔲 T⟩ (E 11 R) := by
    refine ⟨w595790.E 11, f1, hT, rfl, w872534, hx, w636601 _ hT.2 rfl fun h => c₀.2 none ((cn _).trans h),
      fun c => ⟨(w689993 _ _ _ _ 0).1 (sq c).1 f2, fun a b => (w689993 _ _ _ _ 0).1 ((sq c).2 a b) f2⟩,
      fun χ => ⟨(pp χ).1, fun o => ?_⟩, ⟨n, sᶜ, .inl, n0, nb.trans f2, fun χ o => sub_eq_zero.1 (congrFun (w145165 _
        (w948226 sᶜ n (fun m => Sum.elim e₁ e₂ χ (some m)) (pp χ) fun m => (he₁ m).1) fun m hm => ?_) o)⟩, hA,
      fun w ⟨z, w617143, w020316, w209388, w574720⟩ => tan g M lv r R w785716.1 T hT c₀.1 c₀.2 w ⟨z, w617143, w020316, w209388, fun f h => w574720 f (h.mono w816711)⟩, om,
      fun v c χ O hb hV h => w841299 v O hV (by_contra fun hn => h ⟨fun m => Sum.elim e₁ e₂ χ (some m), c.1, fun Z w512847 => ?_,
        fun o c' => ?_, ?_⟩), fun Δ S a1 a2 a3 w560602 => par _ T w591753 c₀.2 Δ S a1 a2 a3 w173738 ?_ _ _ pp⟩
    · rcases χ with m | i
      exacts [((he₁ m).2.1 o).trans f2, ((he₂ i).2 o).trans (w633640 11 R)]
    · simp only [(he₁ _).2.2 m hm, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_compl, hm, not_false_eq_true, if_true]
      ring
    · have := (pp χ).2 Z w512847
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (O.valuation_le_one_iff _).2 ((hV _).2 (hb (o, c')))
      rwa [hx, w902116, Sum.elim_inl, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (c.2 o)))] at this
    · have e := w453208 (fun o => w228282.co M T (o, c.1 o)) _ (pp χ).1 (c.2 none)
      rw [Fintype.prod_option, div_self (c.2 none), _root_.one_zpow, one_mul] at e
      rw [e]
      exact fun z => hn ((congrArg _ (hx c (.inr χ))).trans z)
    · rintro f ⟨⟨P, p1, p2⟩, w042049⟩
      have e : ∀ T' : w300491 (g + r), aeval (Sum.elim (v337716 a) (w902116 c₀.1 (Sum.elim e₁ e₂) T')) (rename (Sum.map id (Sum.map id .inr)) P) = 0 ↔
          aeval (Sum.elim (fun i => (a i : ℂ)) (w902116 c₀.1 e₂ T')) f = 0 := fun T' => by
        rw [MvPolynomial.aeval_rename, ← w028405 p1]
        exact iff_of_eq (congrArg (aeval · P = 0) (funext (by rintro (_ | _ | _) <;> rfl)))
      exact (w560602 _ ((w100780 p2 _).mono (by omega) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ one_le_two w207706)) ((e T).2 w042049)).mono
        fun s h => (e _).1 h
  have e1 : ht x ≤ _ := core g r M k _ _ _ _ _ _ ok subset_rfl t wt
  obtain ⟨p1, p2, w042049⟩ := w708056 k wt
  have e2 := (w407805 (c₀ := c₀.1) h0 w715738.2.2 c₀.2 (fun χ => (pp χ).1) (fun j => x (c₀, j)) (hx c₀)).2 (by
    rintro (_ | m)
    · exact .inl rfl
    by_cases hm : m ∈ s
    · exact .inl (nm m hm)
    refine .inr ⟨.inl m, (((he₁ m).2.2 m hm).trans (if_pos rfl)).trans_ne n0, ?_⟩
    rintro (_ | m') h
    · exact .inr rfl
    by_cases hm' : m' ∈ s
    · exact .inr (nm m' hm')
    · exact .inl (((he₁ m).2.2 m' hm').trans (if_neg fun e => h (congrArg some e))))
  have w694113 : ht (fun j => x (c₀, j)) ≤ ht x := by
    rw [w711638 x, Fintype.sum_prod_type, w711638]
    exact Finset.single_le_sum (f := fun c => ∑ j, w877789 (x (c, j))) (fun _ _ => Finset.sum_nonneg fun _ _ => w307508 _)
      (Finset.mem_univ c₀)
  have w592866 : ∀ b, w877789 (x (c₀, .inl (none, b))) ≤ E 20 R * (w909225 k + Module.finrank ℚ k) := fun b => by
    obtain ⟨u, hu⟩ : ∃ u : w529675 g M × w529675 g M → k, ∀ c, (u c : ℂ) = w022064 (w814753 M (v918804 T)) c :=
      ⟨fun c => ⟨_, by
        have := w919495 (fun _ => c.2) (.inl (none, c.1))
        rwa [w902116, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show x (c₀, .inl (none, b)) = u (b, c₀.1 none) from Subtype.ext ((w872534 b).trans (hu (b, c₀.1 none)).symm)]
    exact (w100778 u _).trans (w217679 g M lv R ⟨w785716.1.1, w011638⟩ _ hT.2 k u w973183 hu)
  have s0 := (w307508 _).trans (w592866 (c₀.1 none))
  have z0 : w877789 (0 : k) = 0 := by rw [w877789, Height.logHeight₁_zero, zero_div]
  have w617143 : w877789 (⟨_, w973183⟩ : k) = 0 := by
    have := (w056784.P.v485831 h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)).2
    push_cast at this
    exact (w056784.P.w992191 h0 k ⟨_, w973183⟩).symm.trans this
  have w033666 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => w673593 (ζ := (⟨_, w973183⟩ : k)) (p := 0) (q := 0)
    (fun w => w877789 w ≤ E 20 R * (w909225 k + Module.finrank ℚ k)) (w617143.trans_le s0)
    (fun b => ⟨w592866 b, by rw [w877789, Height.logHeight₁_inv]; exact w592866 b⟩) (fun _ => z0.trans_le s0) (fun _ => z0.trans_le s0) i
  rw [w711638 (w632472.v760515 _), Fintype.sum_sum_type] at e1
  replace e1 := e1.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (w711638 a).ge w033666) le_rfl) (Nat.cast_nonneg _))
  have a0 : 0 ≤ ht a := (Finset.sum_nonneg fun i _ => w307508 (a i)).trans (w711638 a).ge
  refine e2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w337210) (by positivity)))
  rw [nsmul_eq_mul, Finset.card_univ] at e1
  push_cast
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w694113.trans (e1.trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))) (by norm_num)) (Nat.cast_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Option (Fin 4 × w529675 g M))))
    (Nat.cast_nonneg (E 20 R))) (add_nonneg p2 a0)]
end w056784.w023567
