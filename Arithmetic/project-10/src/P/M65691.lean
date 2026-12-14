module
public import P.M23340

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open MvPolynomial IntermediateField

namespace w251779

section w137641
variable {X s : ℕ}

theorem w326066 (w928473 : w287648) (hX : 2 ≤ X) {a c : ℕ} {y : w658516 s} (h : v489348 X a y) (hac : a ≤ c) :
    v489348 X c y := (w928473 s X a c y y hX).1 h hac

theorem w668631 (w928473 : w287648) (hX : 2 ≤ X) {a c : ℕ} {y y' : w658516 s} (h : v489348 X a y)
    (h' : v489348 X c y') : v489348 X (a + c) (y * y') := (w928473 s X a c y y' hX).2.2.2.1 h h'

theorem w127020 : v489348 X 0 (1 : w658516 s) := by
  unfold v489348
  intro χ r _ _
  simp

theorem w573180 (w928473 : w287648) (hX : 2 ≤ X) {a : ℕ} {y : w658516 s} (h : v489348 X a y) (n : ℕ) :
    v489348 X (n * a) (y ^ n) := by
  induction n with
  | zero => simpa using w127020
  | succ n ih =>
    rw [pow_succ, show (n + 1) * a = n * a + a by ring]
    exact w668631 w928473 hX ih h

theorem w561508 (w928473 : w287648) (hX : 2 ≤ X) {a : ℕ} {ι : Type} (S : Finset ι) (f : ι → w658516 s)
    (h : ∀ i ∈ S, v489348 X a (f i)) : v489348 X (S.card * a) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w127020
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (S.card + 1) * a = a + S.card * a by ring]
    exact w668631 w928473 hX (h i (Finset.mem_insert_self i S)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem w920146 {σ : Type} {a c : ℕ} (hX : 2 ≤ X) {P : MvPolynomial σ ℤ} (h : v721114 X a P) (hac : a ≤ c) :
    v721114 X c P :=
  ⟨h.1.trans hac, h.2.trans (Nat.pow_le_pow_right (by omega) hac)⟩

def w285519 (b : ℕ) : ℕ := 2 * (b + 1) ^ (2 * b + 1)

def w566407 (b : ℕ) : ℕ := b * b + (b + 1) * w285519 b * b

def w019453 (b : ℕ) : ℕ := w566407 b + b

def w701933 (b : ℕ) : ℕ := 3 * (b + 1) * w285519 b + w019453 b

def w212562 (b : ℕ) : ℕ := w701933 b * w701933 b + w701933 b

theorem w175908 {b : ℕ} (w718680 : s ≤ b) :
    2 * ((b + 1) * (w019453 b + 1) ^ s) ≤ (w285519 b + 1) ^ (s + 1) := by
  have hD : w019453 b + 1 ≤ (b + 1) ^ 2 * (w285519 b + 1) := by
    have h : (b + 1) ^ 2 * (w285519 b + 1) = w019453 b + 1 + ((b + 1) * w285519 b + b) := by
      unfold w019453 w566407
      ring
    omega
  have hM : w285519 b = 2 * (b + 1) * ((b + 1) ^ 2) ^ b := by
    unfold w285519
    rw [pow_succ, pow_mul]
    ring
  have hcs : ((b + 1) ^ 2) ^ s ≤ ((b + 1) ^ 2) ^ b := Nat.pow_le_pow_right (by positivity) w718680
  calc 2 * ((b + 1) * (w019453 b + 1) ^ s) ≤ 2 * ((b + 1) * ((b + 1) ^ 2 * (w285519 b + 1)) ^ s) := by
        gcongr
    _ = 2 * (b + 1) * ((b + 1) ^ 2) ^ s * (w285519 b + 1) ^ s := by rw [mul_pow]; ring
    _ ≤ 2 * (b + 1) * ((b + 1) ^ 2) ^ b * (w285519 b + 1) ^ s := by gcongr
    _ = w285519 b * (w285519 b + 1) ^ s := by rw [hM]
    _ ≤ (w285519 b + 1) * (w285519 b + 1) ^ s := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = (w285519 b + 1) ^ (s + 1) := by ring

theorem w642676 {m n : ℕ} {a c t : ℝ} (hmn : 2 * m ≤ n) (hm : 0 < m) (ha : a ≤ c) (hc : 1 ≤ c)
    (ht : t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m))) : t ≤ n * c := by
  have hmn' : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hmn'
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hbase : 1 ≤ (n : ℝ) * max 1 a := by nlinarith [le_max_left 1 a]
  have he : (m : ℝ) / ((n : ℝ) - m) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  calc t ≤ ((n : ℝ) * max 1 a) ^ ((m : ℝ) / ((n : ℝ) - m)) := ht
    _ ≤ ((n : ℝ) * max 1 a) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase he
    _ = (n : ℝ) * max 1 a := Real.rpow_one _
    _ ≤ n * c := by
        gcongr
        exact max_le hc ha

theorem w769915 (w928473 : w287648) (hHK : w740872) (w534046 : w999631)
    {b : ℕ} {Θ : w658516 s} (v : Option (Fin s) → (w932981 s)⟮(Θ : w384117 s)⟯) (hX : 2 ≤ X) (w718680 : s ≤ b)
    (hΘ : v489348 X b Θ) (w795580 : (minpoly (w222586 s) Θ).natDegree ≤ b) (w573381 : ∀ o, w046834 X b (v o)) :
    ∃ P : MvPolynomial (Option (Fin s)) ℤ, P ≠ 0 ∧ v721114 X (w701933 b) P ∧ aeval v P = 0 := by
  classical
  have hint : IsIntegral (w932981 s) (Θ : w384117 s) := Θ.2.tower_top
  haveI : FiniteDimensional (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯ := adjoin.finiteDimensional hint
  have w485079 : IsIntegral (w222586 s) Θ := Algebra.IsIntegral.isIntegral Θ
  have w921596 : (minpoly (w932981 s) (Θ : w384117 s)).natDegree ≤ b := by
    refine le_trans (Polynomial.natDegree_le_natDegree (minpoly.min (w932981 s) (Θ : w384117 s)
      ((minpoly.monic w485079).map (algebraMap (w222586 s) (w932981 s))) ?_)) ?_
    · rw [Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_subalgebra_coe, minpoly.aeval]
      rfl
    · rw [(minpoly.monic w485079).natDegree_map]
      exact w795580
  have w724927 : Module.finrank (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯ ≤ b := (adjoin.finrank hint).trans_le w921596
  have w774032 : (Θ : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ := mem_adjoin_simple_self (w932981 s) (Θ : w384117 s)
  simp only [w046834] at w573381
  choose y z w275887 w769612 w157985 w787437 w333658 hyz using w573381
  have hwK : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (w285519 b + 1)),
      ((Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (w285519 b - a o) : w658516 s) : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ := by
    intro k a
    push_cast
    exact mul_mem (pow_mem w774032 _) (prod_mem fun o _ => mul_mem (pow_mem (w275887 o) _) (pow_mem (w769612 o) _))
  have hwH : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (w285519 b + 1)),
      v489348 X (w566407 b) (Θ ^ (k : ℕ) * ∏ o, y o ^ (a o : ℕ) * z o ^ (w285519 b - a o)) := by
    intro k a
    have hfac : ∀ o ∈ (Finset.univ : Finset (Option (Fin s))),
        v489348 X (w285519 b * b) (y o ^ (a o : ℕ) * z o ^ (w285519 b - a o)) := by
      intro o _
      have h := w668631 w928473 hX (w573180 w928473 hX (w157985 o) (a o : ℕ))
        (w573180 w928473 hX (w787437 o) (w285519 b - a o))
      rwa [← add_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)] at h
    have h := w668631 w928473 hX (w573180 w928473 hX hΘ (k : ℕ)) (w561508 w928473 hX Finset.univ _ hfac)
    refine w326066 w928473 hX h ?_
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
    have hk : (k : ℕ) ≤ b := Nat.lt_succ_iff.1 k.2
    have h1 : (k : ℕ) * b ≤ b * b := Nat.mul_le_mul_right _ hk
    have h2 : (s + 1) * (w285519 b * b) ≤ (b + 1) * (w285519 b * b) := Nat.mul_le_mul_right _ (by omega)
    calc (k : ℕ) * b + (s + 1) * (w285519 b * b) ≤ b * b + (b + 1) * (w285519 b * b) := Nat.add_le_add h1 h2
      _ = w566407 b := by unfold w566407; ring
  have w592256 : ∀ (k : Fin (b + 1)) (a : Option (Fin s) → Fin (w285519 b + 1)), ∃ P : w222586 s,
      algebraMap (w222586 s) (w932981 s) P = Algebra.trace (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯ ⟨_, hwK k a⟩ ∧
        v489348 X (w566407 b + b) (v671116 P) :=
    fun k a => (w534046 X (w566407 b) b s (w932981 s)⟮(Θ : w384117 s)⟯ _ (hwK k a) hX w724927 (hwH k a)).2.2.1
  choose P w509811 w550723 using w592256
  have hPc : ∀ k a, (P k a).totalDegree ≤ w019453 b ∧ ∀ m, ((P k a).coeff m).natAbs ≤ X ^ w019453 b :=
    fun k a => ⟨(hHK X (w566407 b + b) s (P k a) hX (w550723 k a)).1,
      (hHK X (w566407 b + b) s (P k a) hX (w550723 k a)).2.1⟩
  let A : Matrix (Fin (b + 1) × (Fin s → Fin (w019453 b + 1))) (Option (Fin s) → Fin (w285519 b + 1)) ℤ :=
    Matrix.of fun r a => (P r.1 a).coeff (Finsupp.equivFunOnFinite.symm fun i => ((r.2 i : ℕ)))
  have hrows : Fintype.card (Fin (b + 1) × (Fin s → Fin (w019453 b + 1))) =
      (b + 1) * (w019453 b + 1) ^ s := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hcols : Fintype.card (Option (Fin s) → Fin (w285519 b + 1)) = (w285519 b + 1) ^ (s + 1) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have h2 := w175908 (s := s) w718680
  have hpos : 0 < (b + 1) * (w019453 b + 1) ^ s := by positivity
  obtain ⟨t, w846707, w552858, w147913⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hrows, hcols]; omega) (by rw [hrows]; exact hpos)
  have hAn := (Matrix.norm_le_iff (A := A) (by positivity : (0 : ℝ) ≤ ((X ^ w019453 b : ℕ) : ℝ))).2
    fun r a => by
      simp only [A, Matrix.of_apply]
      rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (hPc r.1 a).2 _
  have w679938 := w642676 (by rw [hrows, hcols]; exact h2) (by rw [hrows]; exact hpos) hAn
    (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) w147913
  rw [hcols] at w679938
  have w802162 : ∀ a, (t a).natAbs ≤ (w285519 b + 1) ^ (s + 1) * X ^ w019453 b := by
    intro a
    have h := (norm_le_pi_norm t a).trans w679938
    rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  obtain ⟨ex, w145967⟩ : ∃ ex : (Option (Fin s) → Fin (w285519 b + 1)) → (Option (Fin s) →₀ ℕ),
      ∀ a o, ex a o = a o := ⟨fun a => Finsupp.equivFunOnFinite.symm fun o => (a o : ℕ), fun a o => by simp⟩
  have hex : Function.Injective ex := by
    intro a a' h
    funext o
    have h' := congrArg (fun f : Option (Fin s) →₀ ℕ => f o) h
    simp only [w145967] at h'
    exact Fin.ext h'
  obtain ⟨P₀, w249805⟩ : ∃ P₀ : MvPolynomial (Option (Fin s)) ℤ, P₀ = ∑ a, monomial (ex a) (t a) := ⟨_, rfl⟩
  have hcoeff : ∀ a, P₀.coeff (ex a) = t a := by
    intro a
    rw [w249805, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      rw [if_neg fun h => ha' (hex h)]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hsupp : ∀ m ∈ P₀.support, ∃ a, ex a = m := by
    intro m hm
    by_contra hno
    push_neg at hno
    apply mem_support_iff.1 hm
    rw [w249805, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    exact Finset.sum_eq_zero fun a _ => if_neg (hno a)
  have hP₀ : P₀ ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 w846707
    intro h
    apply ha
    rw [← hcoeff a, h]
    simp
  have w581295 : ∀ a, ((ex a).sum fun _ e => e) ≤ (b + 1) * w285519 b := by
    intro a
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [w145967]
    calc ∑ o, ((a o : ℕ)) ≤ ∑ _o : Option (Fin s), w285519 b :=
          Finset.sum_le_sum fun o _ => Nat.lt_succ_iff.1 (a o).2
      _ = (s + 1) * w285519 b := by simp
      _ ≤ (b + 1) * w285519 b := Nat.mul_le_mul_right _ (by omega)
  have w686147 : P₀.totalDegree ≤ (b + 1) * w285519 b := by
    rw [totalDegree]
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨a, rfl⟩ := hsupp m hm
    exact w581295 a
  have w239942 : w526300 P₀ ≤ ∑ a, (t a).natAbs := by
    unfold w526300
    calc ∑ m ∈ P₀.support, (P₀.coeff m).natAbs ≤ ∑ m ∈ Finset.univ.image ex, (P₀.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => Nat.zero_le _
          obtain ⟨a, rfl⟩ := hsupp m hm
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      _ = ∑ a, (t a).natAbs := by
          rw [Finset.sum_image fun a _ a' _ h => hex h]
          simp only [hcoeff]
  have w740289 : v721114 X (w701933 b) P₀ := by
    have h3 : 3 * (b + 1) * w285519 b = (b + 1) * w285519 b + 2 * ((b + 1) * w285519 b) := by ring
    refine ⟨w686147.trans (by unfold w701933; omega), ?_⟩
    have w754126 : w285519 b + 1 ≤ X ^ w285519 b := w047786 hX _
    have hcard : (w285519 b + 1) ^ (s + 1) ≤ X ^ ((b + 1) * w285519 b) := by
      calc (w285519 b + 1) ^ (s + 1) ≤ (X ^ w285519 b) ^ (s + 1) := Nat.pow_le_pow_left w754126 _
        _ = X ^ ((s + 1) * w285519 b) := by rw [← pow_mul, mul_comm]
        _ ≤ X ^ ((b + 1) * w285519 b) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    calc w526300 P₀ ≤ ∑ a, (t a).natAbs := w239942
      _ ≤ ∑ _a : Option (Fin s) → Fin (w285519 b + 1), (w285519 b + 1) ^ (s + 1) * X ^ w019453 b :=
          Finset.sum_le_sum fun a _ => w802162 a
      _ = (w285519 b + 1) ^ (s + 1) * ((w285519 b + 1) ^ (s + 1) * X ^ w019453 b) := by
          rw [Finset.sum_const, Finset.card_univ, hcols, smul_eq_mul]
      _ ≤ X ^ ((b + 1) * w285519 b) * (X ^ ((b + 1) * w285519 b) * X ^ w019453 b) := by
          gcongr
      _ = X ^ (2 * ((b + 1) * w285519 b) + w019453 b) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ X ^ w701933 b := Nat.pow_le_pow_right (by omega) (by unfold w701933; omega)
  obtain ⟨y', hy'⟩ : ∃ y' : Option (Fin s) → (w932981 s)⟮(Θ : w384117 s)⟯, ∀ o, ((y' o : (w932981 s)⟮(Θ : w384117 s)⟯) : w384117 s) = y o :=
    ⟨fun o => ⟨y o, w275887 o⟩, fun o => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option (Fin s) → (w932981 s)⟮(Θ : w384117 s)⟯, ∀ o, ((z' o : (w932981 s)⟮(Θ : w384117 s)⟯) : w384117 s) = z o :=
    ⟨fun o => ⟨z o, w769612 o⟩, fun o => rfl⟩
  obtain ⟨θ, hθ, w103763⟩ : ∃ θ : (w932981 s)⟮(Θ : w384117 s)⟯, θ = AdjoinSimple.gen (w932981 s) (Θ : w384117 s) ∧ (θ : w384117 s) = Θ :=
    ⟨_, rfl, AdjoinSimple.coe_gen _ _⟩
  have hwe : ∀ k a, (⟨_, hwK k a⟩ : (w932981 s)⟮(Θ : w384117 s)⟯) = θ ^ (k : ℕ) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o) := by
    intro k a
    apply Subtype.ext
    push_cast [hy', hz', w103763]
    rfl
  have w465089 : ∀ k : Fin (b + 1), ∑ a, t a • P k a = 0 := by
    intro k
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [show (0 : w222586 s).coeff m = 0 by simp, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hm : ∀ i, m i ≤ w019453 b
    · have w908846 := congrFun w552858 (k, fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply, Fin.val_mk,
        Finsupp.equivFunOnFinite_symm_coe] at w908846
      rw [← w908846]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · push_neg at hm
      obtain ⟨i, hi⟩ := hm
      refine Finset.sum_eq_zero fun a _ => ?_
      have hc : (P k a).coeff m = 0 := by
        by_contra hc
        have h1 := le_totalDegree (mem_support_iff.2 hc)
        have h2 := w158961 m i
        have h3 := (hPc k a).1
        omega
      rw [hc, mul_zero]
  have w438424 : ∀ k : Fin (b + 1), Algebra.trace (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯
      (θ ^ (k : ℕ) * ∑ a, (t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o)) = 0 := by
    intro k
    rw [Finset.mul_sum]
    have w220495 : ∀ a, θ ^ (k : ℕ) * ((t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o)) =
        t a • (⟨_, hwK k a⟩ : (w932981 s)⟮(Θ : w384117 s)⟯) := by
      intro a
      rw [hwe, zsmul_eq_mul]
      ring
    simp only [w220495, map_sum, map_zsmul, ← w509811]
    have h := congrArg (algebraMap (w222586 s) (w932981 s)) (w465089 k)
    simp only [map_sum, map_zsmul, map_zero] at h
    exact h
  have hE : (∑ a, (t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o)) = 0 := by
    have w745081 : Algebra.traceForm (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯
        (∑ a, (t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o)) = 0 := by
      refine (adjoin.powerBasis hint).basis.ext fun i => ?_
      rw [PowerBasis.basis_eq_pow, adjoin.powerBasis_gen, Algebra.traceForm_apply, LinearMap.zero_apply, mul_comm,
        ← hθ]
      have hi : (i : ℕ) < b + 1 := by
        have h : (i : ℕ) < (adjoin.powerBasis hint).dim := i.2
        have h' := adjoin.powerBasis_dim hint
        omega
      exact w438424 ⟨i, hi⟩
    have hnd := traceForm_nondegenerate (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯
    have hz : ∀ n, Algebra.traceForm (w932981 s) (w932981 s)⟮(Θ : w384117 s)⟯
        (∑ a, (t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o)) n = 0 :=
      fun n => by rw [w745081]; rfl
    exact hnd.1 _ hz
  have w483633 : ∀ o, v o * z' o = y' o := fun o => Subtype.ext (by push_cast [hy', hz']; exact hyz o)
  have w646018 : ∀ o, z' o ≠ 0 := by
    intro o h
    apply w333658 o
    have h' : ((z' o : (w932981 s)⟮(Θ : w384117 s)⟯) : w384117 s) = 0 := by rw [h]; rfl
    rw [hz'] at h'
    exact Subtype.ext h'
  have hrel : aeval v P₀ * ∏ o, z' o ^ w285519 b =
      ∑ a, (t a : (w932981 s)⟮(Θ : w384117 s)⟯) * ∏ o, y' o ^ (a o : ℕ) * z' o ^ (w285519 b - a o) := by
    rw [w249805, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [aeval_monomial, eq_intCast, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    rw [w145967, ← w483633 o, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (a o).2)]
  have w728137 : ∏ o, z' o ^ w285519 b ≠ 0 := Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (w646018 o)
  exact ⟨P₀, hP₀, w740289, (mul_eq_zero.1 (hrel.trans hE)).resolve_right w728137⟩

end w137641

end w251779

open w251779 in
theorem w355211 : w660794 := by
  intro w928473 _ hHK w534046 w784561
  refine ⟨w212562, fun G _ hG X b s Θ 𝒟 v j hX w718680 hΘ w795580 w573381 h1 h2 => ?_⟩
  obtain ⟨P₀, hP₀, hs, w403388⟩ := w769915 w928473 hHK w534046 v hX w718680 hΘ w795580 w573381
  obtain ⟨P, hPs, w561988, hn, hj⟩ := w588648 w784561 𝒟.D v j h1 h2 hX P₀ hP₀ hs w403388
  exact ⟨P, w920146 hX hPs (hG b), w561988, hn, hj⟩

end w439130.w966260.w930355
