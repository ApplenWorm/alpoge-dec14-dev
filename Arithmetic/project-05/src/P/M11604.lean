module
public import P.M62110
public import P.M62924
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Polynomial Finset w667230 w439130.V.w052580

namespace w547480

section Norms
variable (hL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F)
include hL

private theorem w616715 {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem w303786 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem v760769 : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have w713276 : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ w713276).1 hm.symm

private theorem v678537 (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, v760769 hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem v830628 (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem w368845 (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := v830628 hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, v678537 hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, v678537 hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem w799547 {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, w000881⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at w000881
    exact one_ne_zero w000881
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at w000881
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right w000881

end Integral

section w874488
variable {k : Type} [Field k] {V : w667230 k}

private theorem w112336 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    w462873 U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : w078076 x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem w636695 (hC : w825710) (hU : w207360) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : w462873 U t) (ht' : w462873 U' t')
    (w713276 : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, w078076 x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O w713276 fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem w986827 {D : V.v211053} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.w660656 U f)
    (hf' : D.w660656 U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : w784698 x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).v308409
  have he := D.w707000 x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end w874488

section Values
variable {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F]

private theorem w797314 (P : V.v294081 F) {g : V.K} (hg : w078076 P.pt g) (n : ℕ) :
    P.v080867 (g ^ n) = P.v080867 g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), v294081.v728586, map_one]
  | succ n ih =>
    rw [pow_succ, P.w289981 ((w461946 P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem w963184 (P : V.v294081 F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, w078076 P.pt (u i)) : P.v080867 (∑ i ∈ S, u i) = ∑ i ∈ S, P.v080867 (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), v294081.v728586, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.w127389 (hu a) ((w461946 P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem w729664 (P : V.v294081 F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : w078076 P.pt g)
    (hd : ∀ m, w078076 P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.v080867 g ^ n = ∑ m ∈ range n, P.v080867 (d m) * P.v080867 g ^ m := by
  have hm : ∀ m, w078076 P.pt (d m * g ^ m) := fun m =>
    (w461946 P.pt).mul_mem (hd m) ((w461946 P.pt).pow_mem hg m)
  have := congrArg P.v080867 h
  rw [w797314 P hg, w963184 P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.w289981 (hd m) ((w461946 P.pt).pow_mem hg m),
      w797314 P hg]

end Values

private theorem w727484 (hL : w110534) (w982678 : w558349) (hC : w825710) (hU
    : w207360)
    {k : Type} [Field k] [NumberField k] {V : w667230 k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : w462873 U t) (ht' : w462873 U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.v211053} {f f' : V.K} (hf : D.w660656 U f) (hf' : D.w660656 U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.v080867 (t' j)) ≤ w.bound N) →
          w.norm (P.v080867 (f' / f)) ≤ w.bound M ∧ w.norm (P.v080867 (f / f')) ≤ w.bound M := by
  by_cases w713276 : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ w713276⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → w078076 x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', w538510⟩ := w636695 hC hU ht ht' w713276 hne' O hO hk
    exact w538510 g (hg x hx hx')
  have w313712 : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → w078076 x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F),
        (∀ j, w078076 P.pt (T j)) → (∀ j, w.norm (P.v080867 (T j)) ≤ w.bound N) → w078076
            P.pt g →
          w.norm (P.v080867 g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := w799547 (k := k) T g (hmem g hg)
    choose w982008 w070265 using fun m => w982678 k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, w982008 m, fun F _ _ _ P w hreg w700477 w220496 => ?_⟩
    have w107972 := w729664 P w220496 (fun m => (w070265 m F P w hreg w700477).1) heq
    rw [← w303786 hL]
    refine w368845 hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) w107972
    exact (w070265 m F P w hreg w700477).2.trans (w616715 hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := w313712 (f' / f) fun x hx hx' => (w986827 hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := w313712 (f / f') fun x hx hx' => (w986827 hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, w078076 P.pt (T j) := by
    rintro (j | j)
    · exact w112336 ht j hP
    · exact w112336 ht' j hP'
  have w700477 : ∀ j, w.norm (P.v080867 (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg w700477 (w986827 hf hf' hP hP').2.1).trans
      (w616715 hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg w700477 (w986827 hf' hf hP' hP).2.1).trans (w616715 hL w
        (dvd_mul_left _ _))⟩

end w547480

open w547480 in
theorem w535947 : w547480 := by
  intro hL w982678 hC hU k _ _ V q s 𝒜 D f l hf w113067 x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.w817967 i₀, fun N => ?_⟩
  choose M hM using fun i => w727484 hL w982678 hC hU (𝒜.w817967 i) (𝒜.w817967 i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp w700477 => ?_⟩
  obtain ⟨i, hi, hl⟩ := w113067 F P w
  have hti : ∀ j, w.norm (P.v080867 (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 w700477
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti w700477
  have hdvd := w616715 hL w (dvd_prod_of_mem M (mem_univ i))
  have w971338 : w784698 P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : w784698 P.pt (f i) := by
    have := (hf i P.pt hi.1).mul w971338
    rwa [div_mul_cancel₀ _ (D.w707000 _)] at this
  have hg := w986827 (hf i) (hf i₀) hi.1 hP
  have w107972 : P.v080867 (f i₀) = P.v080867 (f i₀ / f i) * P.v080867 (f i) := by
    rw [← P.w289981 hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.v080867 (f i / f i₀) = (P.v080867 (f i₀ / f i))⁻¹ := by
    rw [← P.w196657 hg, inv_div]
  have w451795 := (hL F).1 w
  have hpos : 0 < w.norm (P.v080867 (f i₀ / f i)) :=
    lt_of_le_of_ne (w451795 _ 0).2.2.1 fun h => (P.w603097.2 hg) ((w451795 _ 0).2.2.2.1.1
        h.symm)
  have w605780 : 0 < w.norm (P.v080867 (f i)) :=
    lt_of_le_of_ne (w451795 _ 0).2.2.1 fun h => (P.w603097.2 hui) ((w451795 _ 0).2.2.2.1.1
        h.symm)
  rw [hl, w107972, (w451795 _ _).1, Real.log_mul hpos.ne' w605780.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (w451795 _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end w439130.v875870
