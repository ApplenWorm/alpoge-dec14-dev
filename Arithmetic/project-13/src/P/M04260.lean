import P.M38878
import P.M28137
import P.M67784
import P.M58801

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w509001 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]

private theorem w948664 {σ : Type} (c : ℕ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * w v) a = c * Finsupp.weight w a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, mul_add]
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; ring

private theorem w720822 {σ τ : Type} (f : σ → τ) (e : σ → ℕ) (w : τ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight w (w846084.up f e a) = Finsupp.weight (fun v => e v * w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k => rw [w846084.w146618, Finsupp.weight_single, Finsupp.weight_single,
                    smul_eq_mul, smul_eq_mul]; ring

private theorem w198637 {σ : Type} {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (a : σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add]; exact add_le_add ha hb
  | single u k => rw [Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, smul_eq_mul]; exact
                    Nat.mul_le_mul_left _ (h u)

private theorem v272053 {σ K : Type} [CommRing K] {S : Set (σ →₀ ℕ)}
    {m : σ →₀ ℕ} (hm : m ∈ S) (c : K) :
    monomial m c ∈ restrictSupport K S :=
  (mem_restrictSupport_iff _).2 fun x hx => by
    rw [Finset.mem_coe] at hx
    rwa [Finset.mem_singleton.1 (support_monomial_subset hx)]

section w199037
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n)

private abbrev w276806 : (w056039 ι φ s →₀ ℕ) →+ v174850 (fun _ : w056039 ι φ s => n) :=
  w846084.up (w846084.v906890 (dep := fun _ : w056039 ι φ s => n) fun _ => hn) fun _ => p ^ (n - 1)

private theorem w744804 (K : Type) [Field K] (l : w056039 ι φ s) :
    w199037 p (fun _ : w056039 ι φ s => n) K (X l) =
      X (w846084.v906890 (dep := fun _ : w056039 ι φ s => n) (fun _ => hn) l) ^ p ^ (n - 1) := by
  rw [w199037, aeval_X]
  simp only [w317477, WittVector.coeff_mk, dif_pos hn]
  rfl

private theorem w560339 (K : Type) [Field K] (b : w056039 ι φ s →₀ ℕ) (c : K) :
    w199037 p (fun _ : w056039 ι φ s => n) K (monomial b c) = monomial (w276806 p hn b) c :=
  w846084.w120083 (w744804 p hn K) b c

private theorem w792849 (K : Type) [Field K] {α : Type} (S : Finset α) (m : α → w056039 ι φ s →₀ ℕ)
    (c : α → ℤ) :
    w199037 p (fun _ : w056039 ι φ s => n) K (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (w276806 p hn (m a)) (Int.castRingHom K (c a)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_monomial, w560339]

private theorem w551945 (U : MvPolynomial ι ℤ) :
    rename (Sum.inl : ι → w056039 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain (Sum.inl : ι → w056039 ι φ s) a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => rename_monomial _ _ _

private theorem w916252 (k : ℕ) (τ : ι → ℝ) (a : ι →₀ ℕ) :
    w544844 p n k τ (w276806 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p ^ (n - 1) * Finsupp.weight (w927159 n k τ) a := by
  rw [w544844, w720822, w509001, ← w948664]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [w846084.v906890, pow_zero, mul_one]
  rfl

end w199037

section w727006
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) {p : ℕ}
  [Fact p.Prime]
  {K : Type} [Field K]

private theorem w737806.w712910 (hHL : w737806) {N N' : ℕ} {F G : v129527 K (fun _ : w056039 ι φ s => n)}
    (hF : F ∈ w713174 p K n k τ N) (hG : G ∈ w713174 p K n k τ N') :
    w904492 p K n k hn τ (N + N') (F * G) = w904492 p K n k hn τ N F * w904492 p K n k hn τ N' G :=
  (hHL ι φ n s k hn τ p K N N' F G).1 hF hG

private theorem w737806.w118094 (hHL : w737806) (N : ℕ) :
    w904492 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (v356603 n hn) ^ N :=
  (hHL ι φ n s k hn τ p K 0 N 0 0).2.1

private theorem w737806.w588248 (hHL : w737806) (N : ℕ) (F G : v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (F + G) = w904492 p K n k hn τ N F + w904492 p K n k hn τ N G :=
  (hHL ι φ n s k hn τ p K N N F G).2.2.1

private theorem w737806.w453763 (hHL : w737806) (N : ℕ)
    {F : v129527 K (fun _ : w056039 ι φ s => n)} {d : ℝ}
    (hF : F ∈ w271546 p _ K 1 d) : w904492 p K n k hn τ N F ∈ w271546 p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) :=
  (hHL ι φ n s k hn τ p K N N F F).2.2.2.2.2.1 d hF

include hn in
private theorem w737806.w065528 (hHL : w737806) (E : ℕ) (F : v129527 K (fun _ : w056039 ι φ s => n)) :
    F ∈ w271546 p _ K (w183838 n k τ) E ↔ F ∈ w713174 p K n k τ (p ^ (n - 1) * E) :=
  (hHL ι φ n s k hn τ p K 0 0 F F).2.2.2.2.2.2.2.1 E

private theorem w000143 (N : ℕ) (m : v174850 (fun _ : w056039 ι φ s => n)) (c : K) :
    w904492 p K n k hn τ N (monomial m c) = monomial
        (m + Finsupp.single (v356603 n hn) (N - w544844 p n k τ m)) c := by
  classical
  by_cases hc : c = 0
  · simp [w904492, hc]
  · rw [w904492, support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]

private theorem w737806.w595468 (hHL : w737806) (N : ℕ) {α : Type} (S : Finset α)
    (F : α → v129527 K (fun _ : w056039 ι φ s => n)) :
    w904492 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, w904492 p K n k hn τ N (F a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w904492]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hHL.w588248 hn τ, ih]

private theorem w737806.w688779 (hHL : w737806) {B : v129527 K (fun _ : w056039 ι φ s => n)} {E : ℕ}
    (hB : B ∈ w271546 p _ K (w183838 n k τ) E) (m : ℕ) :
    w904492 p K n k hn τ (p ^ (n - 1) * (m * E)) (B ^ m) = w904492 p K n k hn τ (p ^ (n - 1) * E) B ^ m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, hHL.w118094 hn τ, pow_zero]
  | succ m ih =>
    have w536209 : B ^ m ∈ w713174 p K n k τ (p ^ (n - 1) * (m * E)) := by
      have h := w539713 hB m
      rw [← Nat.cast_mul] at h
      exact (hHL.w065528 hn τ _ _).1 h
    have w573568 : B ∈ w713174 p K n k τ (p ^ (n - 1) * E) := (hHL.w065528 hn τ _ _).1 hB
    rw [pow_succ, pow_succ, ← ih, ← hHL.w712910 hn τ w536209 w573568]
    congr 1
    ring

end w727006

section hom
variable {ι φ : Type} [Fintype ι] [Fintype φ] {n s k : ℕ} (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
  [Fact p.Prime]

private theorem w737806.w913270 (hHL : w737806) (U : MvPolynomial ι ℤ) :
    w904492 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * w110935 (w927159 n k τ) U)
        (w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → w056039 ι φ s) U))) =
      w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _)
              (hom (s := s) (φ := φ) (w927159 n k τ) (w110935 (w927159 n k τ) U) U)) := by
  rw [w551945, hom, w792849 p hn, w792849 p hn, hHL.w595468 hn τ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w000143, w916252, map_add, w846084.w146618, ← mul_tsub]
  rfl

include hn in
private theorem w163614 (U : MvPolynomial ι ℤ) :
    w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → w056039 ι φ s) U)) ∈
      w713174 p (w080701.w702044 p) n k τ (p ^ (n - 1) * w110935 (w927159 n k τ) U) := by
  rw [w551945, w792849 p hn]
  refine Submodule.sum_mem _ fun a ha => v272053 ?_ _
  show w544844 p n k τ _ ≤ _
  rw [w916252]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) ha)

include hn in
private theorem w331912 {d : ℕ} (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _) (rename (Sum.inl : ι → w056039 ι φ s) U)) ∈
      w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 d := by
  rw [w551945, w792849 p hn]
  refine Submodule.sum_mem _ fun a ha => v272053 ?_ _
  show v957260 p 1 _ ≤ (d : ℝ)
  rw [w846084.w465123 (fun _ => hn), w509001]
  have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hU
  exact_mod_cast h1

end hom

private theorem w863354 {n k G c0 w110935 : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) (hG : G ≤ k)
    (hc0 : c0 = (n + 1) * k ^ 2)
    (w041411 : w110935 ≤ c0 * k) :
    G * w110935 + c0 * k + n * k ≤ w438915 n k ∧ G * k + 2 * G + n * k ≤ w438915 n k := by
  have hE : w438915 n k = 12 * (c0 * k ^ 3) := by rw [w438915, w582906, hc0]; ring
  have w809222 : k ≤ k ^ 3 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  have w053627 : k ^ 2 ≤ c0 := by rw [hc0]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have w058584 : k ≤ k ^ 2 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 2 := Nat.pow_le_pow_right hk (by norm_num)
  have e1 : G * w110935 ≤ c0 * k ^ 3 :=
    calc G * w110935 ≤ k * (c0 * k) := Nat.mul_le_mul hG w041411
      _ = c0 * k ^ 2 := by ring
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by norm_num))
  have e2 : c0 * k ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ w809222
  have w694113 : k ^ 2 ≤ c0 * k ^ 3 :=
    calc k ^ 2 ≤ c0 := w053627
      _ = c0 * 1 := (mul_one c0).symm
      _ ≤ c0 * k ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hk)
  have w033666 : n * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have w574061 : G * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega

theorem w232583 : w182755 := by
  intro hHL hPL hBC ι κ φ _ _ _ n s k hn hnk τ ρ u g p _ hτ j hj f w795580 hg A hA
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (n + 1) * k ^ 2 := ⟨_, rfl⟩
  have w528198 : ∀ l, w927159 n k τ l ≤ c0 := fun l => by
    rw [w927159, Nat.ceil_le, hc0, w582906]
    push_cast
    have h := mul_le_mul_of_nonneg_left (hτ l).2
        (by positivity : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2)
    linarith
  have w041411 : w110935 (w927159 n k τ) (u j f) ≤ c0 * k := by
    unfold w110935
    refine Finset.sup_le fun a ha => ?_
    have h1 : Finsupp.weight (fun _ : ι => (1 : ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans w795580
    calc Finsupp.weight (w927159 n k τ) a ≤ Finsupp.weight (fun _ => c0 * 1) a :=
          w198637 (fun l => by rw [mul_one]; exact w528198 l) a
      _ = c0 * Finsupp.weight (fun _ : ι => (1 : ℕ)) a := w948664 c0 (fun _ => 1) a
      _ ≤ c0 * k := Nat.mul_le_mul_left _ h1
  obtain ⟨w367122, w206054⟩ := w863354 hk hnk hg hc0 w041411
  have hGE : g j f * w110935 (w927159 n k τ) (u j f) ≤ w438915 n k := by omega
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨-, -, w169846, w368823⟩ := hPL ι φ n s k hn τ p (w080701.w702044 p) A
  have w916862 : A ∈ w271546 p _ (w080701.w702044 p) (fun l => (w927159 n k τ l : ℝ)) ((c0 : ℝ) * k) := by
    refine w360855.w333856 (ω' := fun _ => (c0 : ℝ))
        (fun l => by exact_mod_cast w528198 l) le_rfl ?_
    refine w606670.2 fun a ha => ?_
    rw [w360855.w840648]
    exact mul_le_mul_of_nonneg_left (w606670.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, w050923⟩ := w169846 k ((c0 : ℝ) * k) hA w916862
  have hφ : w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ (w951190 p n u g j f * A) =
      w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _)
              (rename (Sum.inl : ι → w056039 ι φ s) (u j f))) ^ g j f *
        w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ A := by
    rw [map_mul, show w951190 p n u g j f =
        w199037 p _ _ (map (Int.castRingHom _) (u j f)) ^ g j f from rfl, map_pow, w368823]
  have w573568 := w163614 (φ := φ) (s := s) (k := k) hn τ p (u j f)
  have w780630 := (hHL.w065528 hn τ _ _).2 w573568
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 (w539713 w780630 (g j f)) hφA)
    have h := (Nat.cast_le (α := ℝ)).2 w367122
    push_cast at h
    linarith
  have hA2 : w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ A ∈
      w271546 p _ (w080701.w702044 p) (w183838 n k τ)
              ((w438915 n k - g j f * w110935 (w927159 n k τ) (u j f) : ℕ) : ℝ) := by
    refine w360855.w333856 (fun _ => le_rfl) ?_ hφA
    have h := (Nat.cast_le (α := ℝ)).2 w367122
    rw [Nat.cast_sub hGE]
    push_cast at h ⊢
    linarith
  have w088162 := (hHL.w065528 hn τ _ _).1 hA2
  have w363185 : w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _)
      (rename (Sum.inl : ι → w056039 ι φ s) (u j f))) ^ g j f ∈
      w713174 p (w080701.w702044 p) n k τ (p ^ (n - 1) * (g j f * w110935 (w927159 n k τ) (u j f))) := by
    have h := w539713 w780630 (g j f)
    rw [← Nat.cast_mul] at h
    exact (hHL.w065528 hn τ _ _).1 h
  have hsplit := hHL.w712910 hn τ w363185 w088162
  rw [← mul_add, Nat.add_sub_cancel' hGE] at hsplit
  rw [hφ, show v931748 p (w080701.w702044 p) n k hn τ (w438915 n k) =
      w904492 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * w438915 n k) from rfl,
    hsplit, hHL.w688779 hn τ w780630, hHL.w913270 hn τ p]
  have hp0 : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have w157548 : ∀ m : ℕ, ((p ^ (n - 1) * m : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp0]
  have hH := hHL.w453763 (k := k) hn τ
      (p ^ (n - 1) * (w438915 n k - g j f * w110935 (w927159 n k τ) (u j f))) w050923
  rw [w157548] at hH
  have w722820 := hHL.w453763 (k := k) hn τ (p ^ (n - 1) * w110935 (w927159 n k τ) (u j f))
    (w331912 (φ := φ) (s := s) hn p (u j f) w795580)
  rw [w157548, hHL.w913270 hn τ p] at w722820
  have hX1 : ∀ l : w056039 ι φ s, w199037 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) (X l) ∈
      w271546 p (fun _ : w056039 ι φ s => n) (w080701.w702044 p) 1 1 := fun l => by
    have h := w952297 (p := p) (dep := fun _ : w056039 ι φ s => n) (fun _ => hn)
        (isHomogeneous_X (w080701.w702044 p) l)
    rw [Nat.cast_one] at h
    exact w360855.w123060 h
  obtain ⟨w031892, w588053⟩ := hBC ι κ φ n s k hn hk τ ρ u p (Sum.inr ((⟨j, hj⟩, f), 0))
  have w712491 : w913770 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0 : Fin 2))) =
      hom (s := s) (φ := φ) (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f) - X (w147868 ⟨j, hj⟩ f 0) * X
          (w147868 ⟨j, hj⟩ f 1) := rfl
  rw [w031892, w712491] at w588053
  simp only [map_sub, map_mul, map_X] at w588053
  have w123189 : w179036 (s := s) p n g j f =
      w199037 p _ (w080701.w702044 p) (X (w147868 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) ^ g j f := by
    simp only [w179036, w024830, dif_pos hj, map_X]
  rw [w123189]
  generalize w199037 p _ (w080701.w702044 p) (map (Int.castRingHom _)
    (hom (s := s) (φ := φ) (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f))) = Y at w722820 w588053 ⊢
  generalize w904492 p (w080701.w702044 p) n k hn τ
      (p ^ (n - 1) * (w438915 n k - g j f * w110935 (w927159 n k τ) (u j f)))
    (w049056 (s := s) (φ := φ) p (w080701.w702044 p) n k τ A) = H at hH ⊢
  have hv1 := hX1 (w147868 ⟨j, hj⟩ f 0)
  have he1 := hX1 (w147868 ⟨j, hj⟩ f 1)
  generalize w199037 p _ (w080701.w702044 p) (X (w147868 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = bv at hv1 w588053 ⊢
  generalize w199037 p _ (w080701.w702044 p) (X (w147868 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = w279451 at he1 w588053 ⊢
  have hD0 : (0 : ℝ) ≤ k + w110935 (w927159 n k τ) (u j f) + 2 := by positivity
  have w227441 := w360855.w333856 (fun _ => le_rfl) (by linarith) w722820
      (γ' := k + w110935 (w927159 n k τ) (u j f) + 2)
  have hxD := w360855.w333856 (fun _ => le_rfl)
    (by linarith [Nat.cast_nonneg (α := ℝ) (w110935 (w927159 n k τ) (u j f))]) (w294710 hv1 he1)
    (γ' := k + w110935 (w927159 n k τ) (u j f) + 2)
  have hQ : (∑ i ∈ Finset.range (g j f), Y ^ i * (bv * w279451) ^ (g j f - 1 - i)) ∈
      w271546 p _ (w080701.w702044 p) 1 (g j f * (k + w110935 (w927159 n k τ) (u j f) + 2)) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i + (g j f - 1 - i) ≤ g j f := by have := Finset.mem_range.1 hi; omega
    refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 (w539713 w227441 i) (w539713 hxD _))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') hD0
  have w969259 := geom_sum₂_mul Y (bv * w279451) (g j f)
  have heq : Y ^ g j f * H = bv ^ g j f * (w279451 ^ g j f * H) +
      (Y - bv * w279451) * ((∑ i ∈ Finset.range (g j f), Y ^ i * (bv * w279451) ^ (g j f - 1 - i)) * H) := by
    linear_combination (-H) * w969259
  have hcs : ((w438915 n k - g j f * w110935 (w927159 n k τ) (u j f) : ℕ) : ℝ) =
      w438915 n k - (g j f : ℝ) * w110935 (w927159 n k τ) (u j f) := by rw [Nat.cast_sub hGE, Nat.cast_mul]
  have h2 := (Nat.cast_le (α := ℝ)).2 w206054
  push_cast at h2
  have hgk : (0 : ℝ) ≤ (g j f : ℝ) * k := by positivity
  have w090448 : (0 : ℝ) ≤ (g j f : ℝ) * w110935 (w927159 n k τ) (u j f) := by positivity
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right w588053) ?_)
  · refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 (w539713 he1 _) hH)
    rw [hcs]
    linarith [Nat.cast_nonneg (α := ℝ) (g j f)]
  · refine w360855.w333856 (fun _ => le_rfl) ?_ (w294710 hQ hH)
    rw [hcs]
    linarith

end w439130.E.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w426213 (k i : ℕ) :
    (-1 : ℤ) ^ (i + 1) * ((k + 1 + (i + 1) - 1).choose (i + 1) : ℤ) + (-1) ^ i *
        ((k + 1 + i - 1).choose i : ℤ) =
      (-1) ^ (i + 1) * ((k + (i + 1) - 1).choose (i + 1) : ℤ) := by
  have h1 : k + 1 + (i + 1) - 1 = (k + i) + 1 := by omega
  have h2 : k + 1 + i - 1 = k + i := by omega
  have h3 : k + (i + 1) - 1 = k + i := by omega
  rw [h1, h2, h3, Nat.choose_succ_succ, pow_succ]
  push_cast
  ring

theorem w551574 {R : Type*} [CommRing R] (x : R) (m : ℕ) (hx : x ^ (m + 1) = 0)
    (a b : ℕ → ℤ) (h0 : a 0 = b 0) (h : ∀ i, a (i + 1) + a i = b (i + 1)) :
    (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * (1 + x) =
      ∑ i ∈ Finset.range (m + 1), (b i : R) * x ^ i := by
  have e1 : (∑ i ∈ Finset.range (m + 1), (a i : R) * x ^ i) * x =
      ∑ i ∈ Finset.range m, (a i : R) * x ^ (i + 1) := by
    rw [Finset.sum_mul, Finset.sum_range_succ, mul_assoc, ← pow_succ, hx, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← pow_succ]
  rw [mul_add, mul_one, e1, Finset.sum_range_succ' (fun i => (a i : R) * x ^ i),
    Finset.sum_range_succ' (fun i => (b i : R) * x ^ i), ← h0]
  simp only [← h, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

theorem w976052 {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p]
    (x : WittVector p S)
    (hx : x.coeff 0 = 0) (m : ℕ) : ∀ j < m, (x ^ m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    set y := x ^ m with hy
    have e1 := WittVector.eq_iterate_verschiebung ih
    have e2 : x = (⇑(WittVector.verschiebung (p := p) (R := S)))^[1] (x.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hx
    rw [pow_succ, ← hy, e1, e2, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj

section
variable {ι φ : Type} {s : ℕ}

theorem w361148 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (l : ι) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n (Sum.inl l) =
        w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) := rfl

theorem w414992 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n w568198 = 1 + w714695 p K n := rfl

theorem w920679 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (q : (Fin s × φ) × Fin 4) :
    w768393 (ι := ι) (φ := φ) (s := s) p K n (Sum.inr (Sum.inr q)) =
      w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inr (Sum.inr q)) := rfl

theorem w204577 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    w754557 (ι := ι) (φ := φ) (s := s) K n hn (X (v356603 n hn)) = 1 := by
  rw [w754557]
  refine (aeval_X _ _).trans ?_
  exact if_pos rfl

theorem w981877 (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (v : v973332 (fun _ : w056039 ι φ s => n))
    (w573381 : v ≠ v356603 n hn) : w754557 K n hn (X v) = X v := by
  rw [w754557]
  refine (aeval_X _ _).trans ?_
  exact if_neg w573381

theorem w116300 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n : ℕ) :
    (w714695 (ι := ι) (φ := φ) (s := s) p K n).coeff 0 = 0 := by
  simp [w714695]

theorem w976344 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (w219224 : ℕ) :
    WittVector.truncate n (w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n w219224) *
      WittVector.truncate n (1 + w714695 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n) ^ w219224 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set N := WittVector.truncate (m + 1) (w714695 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p)
      (m + 1)) with w902749
  have hN : N ^ (m + 1) = 0 := by
    rw [w902749, ← map_pow]
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, w976052 _ (w116300 p _ _) (m + 1) i i.isLt]
    simp
  have hB : ∀ w219224, WittVector.truncate (m + 1)
      (w892533 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) (m + 1) w219224) =
      ∑ i ∈ Finset.range (m + 1), ((((-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ) : ℤ)) :
        TruncatedWittVector p (m + 1) _) * N ^ i := by
    intro w219224
    simp only [w892533, map_sum, map_mul, map_intCast, map_pow, w902749]
  rw [map_add, map_one, ← w902749]
  induction w219224 with
  | zero =>
    rw [hB, pow_zero, mul_one, Finset.sum_range_succ']
    simp
  | succ w219224 ih =>
    rw [hB] at ih ⊢
    have step := w551574 N m hN
        (fun i => (-1 : ℤ) ^ i * ((w219224 + 1 + i - 1).choose i : ℤ))
      (fun i => (-1 : ℤ) ^ i * ((w219224 + i - 1).choose i : ℤ)) (by simp) (fun i => w426213 w219224 i)
    beta_reduce at step
    rw [pow_succ, mul_comm ((1 + N) ^ w219224), ← mul_assoc, step, ih]

end

end w439130.E.w735106

end

end
