import P.M21118
import P.M39213
import P.M10249

set_option autoImplicit false
noncomputable section
namespace w299695.U.w410146
open w810138 Submodule Finset MvPolynomial w299695.U.w476069

theorem w809505 {K : Type} [Field K] [Algebra K ℂ] {S : Set ℂ} {z : ℂ} (h : z ∈ insert 1 S) : z ∈ span K (insert 1 S) ^ 1 := by
  rw [pow_one]; exact subset_span h

theorem v537254 (K : Type) [Field K] [CharZero K] [Algebra K ℂ] {κ κ' ι : Type}
    [Fintype κ] [Fintype κ'] [Fintype ι] {j v e n μ g ε : ℕ} (J : Fin (v + 1) → κ)
    (P : κ → MvPolynomial (Fin (v + 2)) ℂ) (hP : ∀ c, (P c).totalDegree ≤ e) (y : Fin j → κ → ℂ) (u : Fin j → κ' → ℂ)
    {ζ : ℂ} (hζ : ζ ^ n = 1) (n0 : 0 < n) (w253539 : ∀ i, y i (J 0) = 1)
    (hz : ∀ i c, eval (Fin.cons (y i c) (y i ∘ J) : Fin (v + 2) → ℂ) (P c) = 0)
    (w713276 : ∀ i c, (finSuccEquiv ℂ (v + 1) (P c)).map (eval (y i ∘ J)) ≠ 0)
    (hu : ∀ x, ∃ (k : ι → ℕ) (a : ι → κ') (b : ι → κ), ∀ i,
      2 ^ g * u i x ^ 4 = ∑ m, ζ ^ k m * (u i (a m) * y i (b m) ^ 3))
    (hμ : Fintype.card κ * (e + 1) ^ (v + 2) ≤ μ) (e1 : e + 1 ≤ ε) (e2 : n + 3 ≤ ε) {r : ℕ} (hr : r = μ + j * v)
    (c : Fin (r + 2) → Fin j → κ') : ∃ t₁ ≤ j * Fintype.card κ + 1, ∃ t₃ ≤ j * Fintype.card κ',
      ∃ Q : MvPolynomial (Fin (r + 2)) K, Q ≠ 0 ∧
        Q.IsHomogeneous ((r + 1) * (1 * ((ε + 1) ^ (r + 1)) ^ t₁ * 4 ^ t₃ * (ε + 1) ^ r * ((r + 1) * j + 1) ^ r)) ∧
        aeval (fun k => ∏ i, u i (c k i)) Q = 0 := by
  classical
  obtain ⟨w744651, c0, a0, w277002⟩ : ∃ T : Finset ℂ, T.card ≤ r ∧ (∀ c (a : Fin (v + 2) → Fin (e + 1)),
      (P c).coeff (Finsupp.equivFunOnFinite.symm fun l => a l) ∈ T) ∧ ∀ i (l : Fin v), y i (J l.succ) ∈ T :=
    ⟨(univ.image fun p : κ × (Fin (v + 2) → Fin (e + 1)) =>
      (P p.1).coeff (Finsupp.equivFunOnFinite.symm fun l => p.2 l)) ∪ univ.image fun p : Fin j × Fin v => y p.1 (J p.2.succ),
      (card_union_le _ _).trans (le_trans (add_le_add (card_image_le.trans (by simpa using hμ))
        (card_image_le.trans (by simp))) hr.ge),
      fun c a => mem_union_left _ (mem_image.2 ⟨(c, a), mem_univ _, rfl⟩),
      fun i l => mem_union_right _ (mem_image.2 ⟨(i, l), mem_univ _, rfl⟩)⟩
  obtain ⟨T1, c1, a1⟩ : ∃ T : Finset ℂ, T.card ≤ j * Fintype.card κ + 1 ∧ ∀ z, z ∈ T ↔ z = ζ ∨ ∃ i c, y i c = z :=
    ⟨insert ζ (univ.image fun p : Fin j × κ => y p.1 p.2),
      (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by simp))), fun z => by simp⟩
  obtain ⟨w561525, w915672, a3⟩ : ∃ T : Finset ℂ, T.card ≤ j * Fintype.card κ' ∧ ∀ z, z ∈ T ↔ ∃ i x, u i x = z :=
    ⟨univ.image fun p : Fin j × κ' => u p.1 p.2, card_image_le.trans (by simp), fun z => by simp⟩
  have w586492 : w486039 K w744651 1 r := v456095 w744651 c0
  have co : ∀ c m, (P c).coeff m ∈ span K (insert 1 (w744651 : Set ℂ)) ^ 1 := fun c m => by
    by_cases hm : m ∈ (P c).support
    · have : (P c).coeff (Finsupp.equivFunOnFinite.symm fun l => m l) ∈ w744651 := a0 c fun l => ⟨m l, Nat.lt_succ_of_le
        ((monomial_le_degreeOf l hm).trans ((degreeOf_le_totalDegree _ l).trans (hP c)))⟩
      rw [show (Finsupp.equivFunOnFinite.symm fun l => m l) = m from Finsupp.ext fun _ => rfl] at this
      exact w809505 (Set.mem_insert_of_mem _ this)
    · rw [notMem_support_iff.1 hm]; exact zero_mem _
  have w888827 : ∀ i l, y i (J l) ∈ span K (insert 1 (w744651 : Set ℂ)) := fun i l => subset_span (by
    induction l using Fin.cases with
    | zero => rw [w253539]; exact Set.mem_insert _ _
    | succ l => exact Set.mem_insert_of_mem _ (w277002 i l))
  have one : ∀ (S : Set ℂ) k, (1 : ℂ) ∈ span K (insert 1 S) ^ k := fun S k => by
    simpa only [one_pow] using pow_mem_pow _ (one_mem' (K := K) S) k
  have g1 := v784864 (e := ε) w586492 T1 fun z hz' => by
    rcases (a1 z).1 hz' with rfl | ⟨i, c, rfl⟩
    · refine ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero n0 1,
        Polynomial.natDegree_X_pow_sub_C.le.trans (by omega), by simp [hζ], fun k => ?_⟩
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      refine sub_mem ?_ ?_ <;> split_ifs
      exacts [one _ _, zero_mem _, one _ _, zero_mem _]
    · refine ⟨_, w713276 i c, Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv _).le.trans
        ((degreeOf_le_totalDegree _ _).trans ((hP c).trans (by omega)))),
        (eval_eq_eval_mv_eval' _ _ _).symm.trans (hz i c), fun k => ?_⟩
      rw [Polynomial.coeff_map, eval_eq]
      refine sum_mem fun m hm => ?_
      have d : ∑ l ∈ m.support, m l ≤ e := (le_totalDegree hm).trans ((Nat.le_add_right _ k).trans
        ((totalDegree_coeff_finSuccEquiv_add_le _ k (support_nonempty.1 ⟨m, hm⟩)).trans (hP c)))
      have := mul_mem_mul (co c (m.cons k)) (v459462 _ m.support fun l _ => pow_mem_pow _ (w888827 i l) (m l))
      rw [← pow_add] at this
      rw [finSuccEquiv_coeff_coeff]
      exact w671133 _ (show 1 + ∑ l ∈ m.support, m l ≤ ε by omega) this
  have w731638 := w489787 (e := ε) g1 w561525 fun z hz' => by
    obtain ⟨i, x, rfl⟩ := (a3 z).1 hz'
    obtain ⟨k, a, b, h⟩ := hu x
    rw [← smul_mem_iff _ (pow_ne_zero g (two_ne_zero' K)), Algebra.smul_def, map_pow, map_ofNat, h i]
    refine sum_mem fun m _ => ?_
    rw [mul_comm (u i _), ← mul_assoc, pow_eq_pow_mod _ hζ]
    refine mul_mem_mul (w671133 _ (show k m % n + 3 ≤ ε by have := Nat.mod_lt (k m) n0; omega) ?_)
      (subset_span ((a3 _).2 ⟨i, a m, rfl⟩))
    rw [pow_add]
    exact mul_mem_mul (pow_mem_pow _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_union_right _ ((a1 _).2 (.inl rfl))))) _)
      (pow_mem_pow _ (subset_span (Set.mem_insert_of_mem _ (Set.mem_union_right _ ((a1 _).2 (.inr ⟨i, b m, rfl⟩))))) _)
  refine ⟨T1.card, c1, w561525.card, w915672, w948433 w731638 _ fun k => ?_⟩
  have := v459462 (span K (insert 1 (((w744651 : Set ℂ) ∪ T1) ∪ w561525))) univ (f := fun i => u i (c k i)) (d := fun _ => 1)
    fun i _ => w809505 (Set.mem_insert_of_mem _ (Set.mem_union_right _ ((a3 _).2 ⟨i, c k i, rfl⟩)))
  rwa [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this

theorem w932752 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) {s : ℂ} (hs : s ≠ 0) (x : κ → ℂ) :
    eval (fun i => x i / s) P = 0 ↔ eval x P = 0 := by
  have : eval (fun i => x i / s) P = eval x P / s ^ k := by
    rw [eval_eq, eval_eq, sum_div]
    refine sum_congr rfl fun m hm => ?_
    simp only [h.degree_eq_sum_deg_support hm, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, mul_div_assoc]
  rw [this, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hs)]

theorem w693740 (s : Set ℂ) (hs : s.Countable) : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ s ⊆ K := by
  have : Countable (Subfield.closure s) := Cardinal.mk_le_aleph0_iff.1
    ((Subfield.cardinalMk_closure_le_max s).trans (max_le (Cardinal.mk_le_aleph0_iff.2 hs) le_rfl))
  refine ⟨(algebraicClosure (Subfield.closure s) ℂ).toSubfield, ?_,
    (algebraicClosure.isAlgClosure (Subfield.closure s) ℂ).isAlgClosed, fun x hx =>
      (algebraicClosure (Subfield.closure s) ℂ).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩⟩
  exact (Algebraic.countable (Subfield.closure s) ℂ).mono fun x hx => mem_algebraicClosure_iff.1 hx

theorem w416847 (fx : w409063) : w909412 := by
  intro w683382 gen _ int g j M M' e R V V' lv w517423 w542225 hM hR hj hM' hm' hμ sV w577872 w528567 hd c
  classical
  obtain ⟨J, w513829⟩ := v255836 fx lv sV
  generalize w293545 M V = v at *
  choose e' P p1 p2 w042049 w182631 using fun c => hd (Fin.cons c J)
  choose k w456038 w475049 using fun c => (w042049 c).1
  have M0 : 0 < M := lv.1.1
  have w487082 : 0 < M' := w517423.1.1
  obtain ⟨ι, hι⟩ := int g M M' w487082 (Dvd.dvd.trans (by norm_num) lv.1.2.1) hM
  choose ι h1 using ι
  obtain ⟨K, K1, K2, w513889⟩ := w693740 (Set.range fun p : w529675 g M × (Fin (v + 2) →₀ ℕ) => (P p.1).coeff p.2)
    (Set.countable_range _)
  obtain ⟨p, w087246, w105579, -⟩ := gen g j M' (fun _ => V') K w517423 w542225 K1 K2 fun _ => w577872
  have sg : ∀ τ ∈ V', τ ∈ w499241 g := fun τ hτ => by obtain ⟨T, -, rfl⟩ := w577872.1; exact hτ.1
  have sub : ∀ τ ∈ V', τ ∈ V := fun τ hτ => w528567 ▸ ⟨1, one_mem _, τ, hτ, (w434710.w010344 fx.w586532 τ).symm⟩
  have w057762 : ∀ {σ τ : Type} (f : σ → τ) (Q : MvPolynomial σ ℂ), (∀ m, Q.coeff m ∈ K) → ∀ m, (rename f Q).coeff m ∈ K :=
    fun f Q h m => by
      rw [Q.as_sum, map_sum, coeff_sum]
      refine sum_mem fun m' _ => ?_
      rw [rename_monomial, coeff_monomial]
      split_ifs
      exacts [h m', zero_mem _]
  have w902116 : ∀ i k (Q : MvPolynomial (Fin (v + 1)) ℂ), Q.IsHomogeneous k → (∀ m, Q.coeff m ∈ K) →
      eval (w814753 M (p i) ∘ J) Q = 0 → Q = 0 := fun i k Q h2 h3 h4 => w513829 k Q h2 fun τ hτ => by
    have ev : ∀ τ, eval (w814753 M' τ) (rename (ι ∘ J) Q) = eval (w814753 M τ ∘ J) Q := fun τ => by
      rw [eval_rename]; exact congrArg (fun x => eval x Q) (funext fun l => (h1 _ τ).symm)
    obtain ⟨γ, hγ, τ', hτ', rfl⟩ : τ ∈ w059429 (w006465 g M) V' := w528567 ▸ hτ
    obtain ⟨s, hs, e⟩ := ((fx.w524808 g M _ lv.1).1 γ).1 hγ τ' (sg _ hτ')
    have := ((w087246 i).2 hτ').2 _ ⟨k, _, h2.rename_isHomogeneous, w057762 (ι ∘ J) Q h3, rfl⟩ ((ev _).trans h4)
    rw [← w932752 h2 hs, ← (ev τ').symm.trans this, e]
    exact congrArg (fun x => eval x Q) (funext fun l => mul_div_cancel_left₀ _ hs)
  have t0 : ∀ i, w814753 M (p i) (J 0) ≠ 0 := fun i h => X_ne_zero (0 : Fin (v + 1)) (w902116 i 1 _ (isHomogeneous_X ℂ 0)
    (fun m => by rw [X, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _]) (by simpa using h))
  have inj : Function.Injective J := fun a b h => X_injective (sub_eq_zero.1 (w513829 1 _
    ((isHomogeneous_X ℂ a).sub (isHomogeneous_X ℂ b)) fun τ _ => by simp [h]))
  have cd : ∀ N, Fintype.card (w529675 g N) = N ^ (2 * g) := fun N => by simp [two_mul]
  have w573381 : v + 1 ≤ M ^ (2 * g) := by simpa [cd] using Fintype.card_le_of_injective J inj
  have hm : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_left (Nat.le_of_dvd w487082 hM) _).trans hm'
  have he : e + 1 ≤ R := le_trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (by omega))) hμ
  have hζ : w882505 M' ^ (2 * M' ^ 2) = 1 := by
    have : (M' : ℂ) ≠ 0 := by exact_mod_cast w487082.ne'
    rw [w882505, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  obtain ⟨t₁, a1, t₃, a3, Q, w828684, w413276, w565278⟩ := v537254 ℚ (e := e) (g := g) (ε := 2 * R ^ 2 + 3) (μ := v665522 g M e) J P
    (fun c => (w475049 c).totalDegree_le.trans ((w456038 c).trans (by exact_mod_cast p1 c)))
    (fun i c => w814753 M (p i) c / w814753 M (p i) (J 0)) (fun i x => w814753 M' (p i) x / w814753 M (p i) (J 0)) hζ (by positivity)
    (fun i => div_self (t0 i))
    (fun i c => by
      rw [← (w932752 (w475049 c) (t0 i) _).2 (w182631 c _ (sub _ (w087246 i).1))]
      exact congrArg (fun x => eval x (P c)) (funext fun l => by induction l using Fin.cases <;> rfl))
    (fun i c h => p2 c ((map_eq_zero_iff _ (finSuccEquiv ℂ (v + 1)).injective).1 (Polynomial.ext fun l => by
      by_cases hl : l ≤ k c
      · have hh := (w475049 c).finSuccEquiv_coeff_isHomogeneous l (k c - l) (by omega)
        refine w902116 i _ _ hh (fun m => by rw [finSuccEquiv_coeff_coeff]; exact w513889 ⟨(c, _), rfl⟩)
          ((w932752 hh (t0 i) _).1 ?_)
        have := congrArg (fun U => Polynomial.coeff U l) h
        rwa [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (((natDegree_finSuccEquiv _).le.trans
          ((degreeOf_le_totalDegree _ _).trans (w475049 c).totalDegree_le)).trans_lt (not_le.1 hl)))))
    (fun x => by
      obtain ⟨k, a, b, h⟩ := hι x
      refine ⟨k, a, b, fun i => ?_⟩
      rw [div_pow, ← mul_div_assoc, h _ (sg _ (w087246 i).1), sum_div]
      exact sum_congr rfl fun m _ => by ring)
    (by rw [cd]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) (by nlinarith)
    (by have := Nat.pow_le_pow_left hM' 2; omega) rfl fun l i => c l ∘ Sum.map (v276258 i) (v276258 i)
  rw [cd] at a1 a3
  have w904834 := w413276.map (algebraMap ℚ ℂ)
  refine ⟨_, map (algebraMap ℚ ℂ) Q, Nat.cast_le.2 (w938564 hR ?_),
    fun h => w828684 (map_injective _ (algebraMap ℚ ℂ).injective (h.trans (map_zero _).symm)),
    ⟨⟨_, le_rfl, w904834⟩, fun m => ⟨Q.coeff m, by rw [coeff_map]; rfl⟩⟩, ?_⟩
  · have w277002 : ∀ l, Le l R R := fun _ => Le.v570375 le_rfl
    have n1 : ∀ l, Le l R 1 := fun _ => Le.v952775
    have w570428 : ∀ l, Le l R 2 := fun _ => Le.v952775
    have w074350 : ∀ l, Le l R 3 := fun _ => Le.v952775
    have w809400 : ∀ l, Le l R 4 := fun _ => Le.v952775
    have bv : Le 0 R v := Le.v570375 (by omega)
    have w059037 : Le 5 R (v665522 g M e + j * v) := ((Le.v570375 hμ).add ((Le.v570375 hj).mul bv)).mono
    have w747348 : Le 2 R t₁ := (((w277002 0).mul (w277002 0)).add (n1 _)).v558824 (a1.trans (Nat.succ_le_succ (Nat.mul_le_mul hj hm)))
    have w462446 : Le 1 R t₃ := ((w277002 0).mul (w277002 0)).v558824 (a3.trans (Nat.mul_le_mul hj hm'))
    have w914570 : Le 5 R (2 * R ^ 2 + 3 + 1) := (((w570428 _).mul ((w277002 0).pow (w570428 _))).add (w074350 _)).add (n1 _)
    generalize v665522 g M e + j * v = r at *
    generalize 2 * R ^ 2 + 3 + 1 = ε at *
    have r1 : Le 6 R (r + 1) := w059037.add (n1 _)
    have f1 : Le 11 R (1 * (ε ^ (r + 1)) ^ t₁) := (n1 _).mul (((w914570.mono (k := 6)).pow r1).pow (w747348.mono (k := 8)))
    have f2 : Le 11 R (4 ^ t₃) := ((w809400 _).pow w462446).mono
    have w207706 : Le 12 R (ε ^ r) := (w914570.pow w059037).mono
    have w816711 : Le 13 R (((r + 1) * j + 1) ^ r) := (((r1.mul (Le.v570375 hj)).add (n1 _)).pow (w059037.mono (k := 8))).mono
    exact ((r1.mono (k := 14)).mul (((f1.mul f2).mul w207706).mul w816711)).mono
  · rintro _ ⟨τ, hτ, rfl⟩
    rw [← eval_rename]
    refine (w105579 τ hτ).2 _ ⟨_, _, w904834.rename_isHomogeneous, w057762 c _ fun m => ?_, rfl⟩ ?_
    · rw [coeff_map]; exact SubfieldClass.ratCast_mem K _
    · show eval _ _ = 0
      rw [eval_rename, ← w932752 w904834 (prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => t0 i), eval_map, ← aeval_def, ← w565278]
      refine congrArg (fun x => aeval x Q) (funext fun l => ?_)
      rw [Function.comp_apply, ((w683382 g j).1 p fun i => sg _ (w087246 i).1).2, prod_div_distrib]

end w299695.U.w410146
