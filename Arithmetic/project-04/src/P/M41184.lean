module
public import P.M62110
public import P.M62924

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry CategoryTheory NumberField Module TopologicalSpace w439130.V.w618655 w439130.V.w052580 w667230

namespace w035312

private theorem w211533 {e e' : ℕ} {ι F : Type} [CommRing F] {t : ι → F} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hc.trans (Nat.pow_le_pow_right two_pos he)⟩, ht⟩

private theorem w998951 (n e : ℕ) : {H : MvPolynomial (Fin n) ℤ | v992012 e H}.Finite := by
  classical
  let S : Finset (Fin n →₀ ℕ) := (Finset.univ : Finset (Fin n → Fin (e + 1))).image
    fun f => Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)
  have hS : ∀ H : MvPolynomial (Fin n) ℤ, v992012 e H → ∀ m ∈ H.support, m ∈ S := by
    intro H hH m hm
    refine Finset.mem_image.2 ⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.le_degreeOf_of_mem_support i hm).trans
        (MvPolynomial.degreeOf_le_totalDegree H i)).trans hH.1
    · ext i
      simp
  have hc : ∀ H : MvPolynomial (Fin n) ℤ, v992012 e H → ∀ m, |H.coeff m| ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hH.2
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]
      positivity
  let φ : MvPolynomial (Fin n) ℤ → S → ℤ := fun H m => H.coeff m
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ : S => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩
    exact Set.mem_univ_pi.2 fun m => abs_le.1 (hc H hH m)
  · intro H hH H' w837062 h
    ext m
    by_cases hm : m ∈ S
    · exact congrFun h ⟨m, hm⟩
    · rw [MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H hH m h'),
        MvPolynomial.notMem_support_iff.1 fun h' => hm (hS H' w837062 m h')]

private theorem w426947 (w634891 : w945519) {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}
    (𝒜 : V.v420879 q s) : ∃ g, 𝒜.v074912 g := by
  choose e he using fun i j => (w634891 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
  refine ⟨q + s + ∑ i, ∑ j, e i j, by omega, fun i j => w211533 (he i j) ?_⟩
  calc e i j ≤ ∑ j, e i j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, e i j :=
      Finset.single_le_sum (f := fun i => ∑ j, e i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := by omega

private theorem w733158 (w899486 : w064737) {k : Type} [Field k] [NumberField k] (V : w667230 k)
    {n : ℕ} (τ : Fin n → V.K) (hτ : AlgebraicIndependent ℚ τ) (e : ℕ) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ x ∉ Z, ∀ H : MvPolynomial (Fin n) ℤ, H ≠ 0 → v992012 e H → w784698 x (MvPolynomial.aeval τ H) := by
  obtain ⟨Z, w512847, h⟩ := (w899486 k V).1 ((fun H => MvPolynomial.aeval τ H) '' {H | H ≠ 0 ∧ v992012 e H})
    (((w998951 n e).subset fun H hH => hH.2).image _) (by
      rintro ⟨H, ⟨hH, -⟩, h0⟩
      apply hH
      have h1 : MvPolynomial.aeval τ (MvPolynomial.map (algebraMap ℤ ℚ) H) = 0 := by
        rw [MvPolynomial.aeval_map_algebraMap]
        exact h0
      exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
        ((hτ.eq_zero_of_aeval_eq_zero _ h1).trans (map_zero _).symm))
  exact ⟨Z, w512847, fun x hx H hH he => h x hx _ ⟨H, ⟨hH, he⟩, rfl⟩⟩

private theorem w234314 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] {ι : Type} [Fintype ι] (g : ι → X.functionField) (hg : ∀ j, ∀ x ∈ U, w078076 x (g j))
    (hu : ∀ x ∈ U, ∃ j, g j ≠ 0 ∧ w078076 x (g j)⁻¹) :
    ∃ c : ι → X.functionField, (∀ j, ∀ x ∈ U, w078076 x (c j)) ∧ ∑ j, c j * g j = 1 := by
  choose s hs using fun j => (w877636 hU (g j)).2 (hg j)
  by_cases hI : Ideal.span (Set.range s) = ⊤
  · have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range s) := hI ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    refine ⟨fun j => X.germToFunctionField U (c j),
      fun j => (w877636 hU _).1 ⟨c j, rfl⟩, ?_⟩
    have h2 := congrArg (X.germToFunctionField U) hc
    simpa [map_sum, map_mul, hs] using h2
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal _ hI
    obtain ⟨j, hj0, hj⟩ := hu _ (w993875 hU ⟨m, hm.isPrime⟩)
    obtain ⟨a, ha, b, hb⟩ := (w716761 hU ⟨m, hm.isPrime⟩ _).1 hj
    exfalso
    apply ha
    have hab : a = b * s j := by
      apply Scheme.germToFunctionField_injective X U
      rw [map_mul, hb, hs j, inv_mul_cancel_right₀ hj0]
    rw [hab]
    exact m.mul_mem_left _ (hIm (Ideal.subset_span ⟨j, rfl⟩))

section Values
variable {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F] [Algebra k F] (P : V.v294081 F)

private theorem w331018 {ι : Type} (y : ι → V.K) (hy : ∀ i, w078076 P.pt (y i))
    (H : MvPolynomial ι ℤ) : w078076 P.pt (MvPolynomial.aeval y H) ∧
      P.v080867 (MvPolynomial.aeval y H) = MvPolynomial.aeval (P.v080867 ∘ y) H := by
  induction H using MvPolynomial.induction_on with
  | C a =>
    have h : (MvPolynomial.aeval y (MvPolynomial.C a) : V.K) = algebraMap k V.K (a : k) := by simp
    refine ⟨h ▸ w956822 _ _, ?_⟩
    rw [h, P.v728586]
    simp
  | add p r hp hr =>
    rw [map_add, map_add, P.w127389 hp.1 hr.1, hp.2, hr.2]
    exact ⟨(w461946 P.pt).add_mem hp.1 hr.1, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, P.w289981 hp.1 (hy i), hp.2]
    exact ⟨(w461946 P.pt).mul_mem hp.1 (hy i), rfl⟩

private theorem w958109 : P.v080867 1 = 1 := by
  have h := P.v728586 1
  rwa [map_one, map_one] at h

private theorem w963184 {ι : Type} (s : Finset ι) (f : ι → V.K) (hf : ∀ j, w078076 P.pt (f j)) :
    w078076 P.pt (∑ j ∈ s, f j) ∧ P.v080867 (∑ j ∈ s, f j) = ∑ j ∈ s, P.v080867 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := P.v728586 0
    rw [map_zero, map_zero] at h
    exact ⟨(w461946 P.pt).zero_mem, by simpa using h⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, P.w127389 (hf j) ih.1, ih.2]
    exact ⟨(w461946 P.pt).add_mem (hf j) ih.1, rfl⟩

end Values

section Norms
variable (hPL : w110534) {F : Type} [Field F] [NumberField F]
include hPL

private theorem v760769 (w : w877358 F) : w.norm 1 = 1 := by
  have h := (hPL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
  have h1 := h.1
  rw [mul_one] at h1
  exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)

private theorem v042286 (w : w877358 F) : w.norm 0 = 0 := ((hPL F).1 w 0 0).2.2.2.1.2 rfl

private theorem v830628 (w : w877358 F) {ι : Type} (s : Finset ι) (z : ι → F) (T : ℝ)
    (hz : ∀ j ∈ s, w.norm (z j) ≤ T) (hT : 0 ≤ T) : w.norm (∑ j ∈ s, z j) ≤ w.bound 2 ^ s.card * T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [v042286 hPL w] using hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
    have hb : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 2).1
    have h1 := ((hPL F).1 w (z j) (∑ i ∈ s, z i)).2.2.2.2
    have ih' := ih fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have w004750 := hz j (Finset.mem_insert_self j s)
    have hp : 1 ≤ w.bound 2 ^ s.card := one_le_pow₀ hb
    calc _ ≤ w.bound 2 * max (w.norm (z j)) (w.norm (∑ i ∈ s, z i)) := h1
      _ ≤ w.bound 2 * (w.bound 2 ^ s.card * T) := by
        gcongr
        exact max_le (w004750.trans (le_mul_of_one_le_left hT hp)) ih'
      _ = _ := by ring

private theorem w556095 (w : w877358 F) : w.bound 1 = 1 := by
  have h := ((hPL F).2.1 w 1 1)
  rw [mul_one] at h
  have h0 : w.bound 1 ≠ 0 := by linarith [h.1]
  exact mul_right_cancel₀ h0 (h.2.1.symm.trans (one_mul _).symm)

private theorem w312872 (w : w877358 F) (N : ℕ+) (m : ℕ) : w.bound (N ^ m) = w.bound N ^ m := by
  induction m with
  | zero => simpa using w556095 hPL w
  | succ m ih => rw [pow_succ, ((hPL F).2.1 w _ _).2.1, ih, pow_succ]

private theorem w616715 (w : w877358 F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, rfl⟩ := h
  rw [((hPL F).2.1 w N c).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hPL F).2.1 w N c).1) ((hPL F).2.1 w c N).1

end Norms

private theorem w286411 {L y S β β₂ : ℝ} {M : ℕ} (hy : 0 < y) (hβ : 1 ≤ β) (w791227 : 1 ≤ β₂)
    (hl : |L + Real.log y| ≤ Real.log β) (w974735 : S * y ≤ β) (w800715 : 1 ≤ β₂ ^ M * (β * (S * y))) :
    0 < S ∧ |L - Real.log S| ≤ Real.log (β₂ ^ M * β ^ 3) := by
  have w365391 : 1 ≤ β₂ ^ M := one_le_pow₀ w791227
  have w047883 : 0 < S * y := by
    by_contra h
    push_neg at h
    have : β₂ ^ M * (β * (S * y)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos (by linarith) h)
    linarith
  have hS : 0 < S := pos_of_mul_pos_left w047883 hy.le
  refine ⟨hS, ?_⟩
  have w463900 : Real.log S = Real.log (S * y) - Real.log y := by
    rw [Real.log_mul hS.ne' hy.ne']
    ring
  have hu : Real.log (S * y) ≤ Real.log β := Real.log_le_log w047883 w974735
  have hd : 0 < β₂ ^ M * β := by positivity
  have hl' : 0 ≤ Real.log (β₂ ^ M * β) + Real.log (S * y) := by
    rw [← Real.log_mul hd.ne' w047883.ne']
    exact Real.log_nonneg (by rw [mul_assoc]; exact w800715)
  have w655561 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have w588167 : 0 ≤ (M : ℝ) * Real.log β₂ := mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg w791227)
  have e1 : Real.log (β₂ ^ M * β ^ 3) = M * Real.log β₂ + 3 * Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have e2 : Real.log (β₂ ^ M * β) = M * Real.log β₂ + Real.log β := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  rw [e2] at hl'
  rw [e1, w463900]
  rw [abs_le] at hl ⊢
  constructor <;> linarith [hl.1, hl.2]

private theorem w686564 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} (𝒜 : V.v420879 q s)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F) (w : w877358 F)
    (hP : ∀ i, P.pt ∈ (𝒜.U i).1) : ∃ i, 𝒜.w912014 P w i := by
  let m : Fin (q + 1) → ℝ := fun i => max 1 (⨆ j, w.norm (P.v080867 (𝒜.t i j)))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hB' j => ?_⟩
  have h1 : m i' ≤ B := max_le hB (Real.iSup_le hB' (zero_le_one.trans hB))
  exact (le_ciSup (f := fun j => w.norm (P.v080867 (𝒜.t i j))) (Set.finite_range _).bddAbove j).trans
    ((le_max_right _ _).trans ((hi i' (Finset.mem_univ _)).trans h1))

private theorem w896091 (hPL : w110534) {k : Type} [Field k] {V : w667230 k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (l : V.w793149) {M : ℕ} (σ : Fin M → V.K) (P : V.v294081 F) (w : w877358 F)
    (a : V.K) (c : Fin M → V.K) (w219439 : ℕ+) (hσ : ∀ j, w078076 P.pt (σ j)) (ha : w784698 P.pt a)
    (hc : ∀ j, w078076 P.pt (c j)) (hsum : ∑ j, c j * (σ j * a) = 1)
    (hl : |l F P w + Real.log (w.norm (P.v080867 a))| ≤ Real.log (w.bound w219439))
    (w974735 : ∀ j, w.norm (P.v080867 (σ j * a)) ≤ w.bound w219439) (hcb : ∀ j, w.norm (P.v080867 (c j)) ≤ w.bound w219439) :
    0 < ⨆ j, w.norm (P.v080867 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.v080867 (σ j)))| ≤ Real.log (w.bound (2 ^ M * w219439 ^ 3)) := by
  have w727006 := (hPL F).1 w
  have hβ : 1 ≤ w.bound w219439 := ((hPL F).2.1 w w219439 1).1
  have w791227 : 1 ≤ w.bound 2 := ((hPL F).2.1 w 2 1).1
  have hy0 : P.v080867 a ≠ 0 := P.w603097.2 ha
  have hy : 0 < w.norm (P.v080867 a) :=
    lt_of_le_of_ne (w727006 (P.v080867 a) 0).2.2.1 (fun h => hy0 ((w727006 (P.v080867 a) 0).2.2.2.1.1 h.symm))
  have hnorm : ∀ j, w.norm (P.v080867 (σ j * a)) = w.norm (P.v080867 (σ j)) * w.norm (P.v080867 a) := fun j => by
    rw [P.w289981 (hσ j) ha.2.1, (w727006 _ _).1]
  have w291150 : ∀ j, w.norm (P.v080867 (σ j)) ≤ ⨆ j, w.norm (P.v080867 (σ j)) :=
    fun j => le_ciSup (f := fun j => w.norm (P.v080867 (σ j))) (Set.finite_range _).bddAbove j
  have hS0 : 0 ≤ ⨆ j, w.norm (P.v080867 (σ j)) := Real.iSup_nonneg fun j => (w727006 _ 0).2.2.1
  have w821551 : (⨆ j, w.norm (P.v080867 (σ j))) * w.norm (P.v080867 a) ≤ w.bound w219439 :=
    (le_div_iff₀ hy).1 (Real.iSup_le (fun j => (le_div_iff₀ hy).2 (hnorm j ▸ w974735 j))
      (div_nonneg (zero_le_one.trans hβ) hy.le))
  have w800715 : 1 ≤ w.bound 2 ^ M * (w.bound w219439 * ((⨆ j, w.norm (P.v080867 (σ j))) * w.norm (P.v080867 a))) := by
    have hreg : ∀ j, w078076 P.pt (c j * (σ j * a)) :=
      fun j => (w461946 P.pt).mul_mem (hc j) ((w461946 P.pt).mul_mem (hσ j) ha.2.1)
    have h1 := (w963184 P Finset.univ _ hreg).2
    rw [hsum, w958109] at h1
    have h2 := v830628 hPL w Finset.univ (fun j => P.v080867 (c j * (σ j * a)))
      (w.bound w219439 * ((⨆ j, w.norm (P.v080867 (σ j))) * w.norm (P.v080867 a))) (fun j _ => by
        rw [P.w289981 (hc j) ((w461946 P.pt).mul_mem (hσ j) ha.2.1), (w727006 _ _).1, hnorm j]
        exact mul_le_mul (hcb j) (mul_le_mul_of_nonneg_right (w291150 j) hy.le)
          (mul_nonneg (w727006 _ 0).2.2.1 hy.le) (zero_le_one.trans hβ)) (by positivity)
    rw [← h1, v760769 hPL w, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  have h := w286411 hy hβ w791227 hl w821551 w800715
  rw [((hPL F).2.1 w _ _).2.1, w312872 hPL w, w312872 hPL w]
  exact h

private theorem w131379 (hPL : w110534) {k : Type} [Field k] [NumberField k] {F : Type} [Field F]
    [NumberField F] [Algebra k F] {M : ℕ} (x : Fin M → F) (lam : w877358 F → ℝ) (N : ℕ+)
    (h : ∀ w, 0 < ⨆ j, w.norm (x j) ∧ |lam w - Real.log (⨆ j, w.norm (x j))| ≤ Real.log (w.bound N)) :
    |(∑ᶠ w, lam w) / finrank k F - Height.logHeight x / finrank k F| ≤ 2 * finrank ℚ k * Real.log (N : ℕ) := by
  classical
  have w727006 := hPL F
  obtain ⟨w271445, hj0⟩ : ∃ j, x j ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have w : w877358 F := Sum.inl (Classical.arbitrary _)
    have h0 : (⨆ j, w.norm (x j)) ≤ 0 :=
      Real.iSup_le (fun j => by rw [hcon j, v042286 hPL w]) le_rfl
    linarith [(h w).1]
  have hx : x ≠ 0 := fun h0 => hj0 (congrFun h0 w271445)
  have w704948 : (Function.support fun w : w877358 F => Real.log (⨆ j, w.norm (x j))).Finite := by
    have hE : ∀ j, {w : w877358 F | x j ≠ 0 ∧ w.norm (x j) ≠ 1}.Finite := fun j => by
      by_cases hj : x j = 0
      · simp [hj]
      · exact (w727006.2.2.1 (x j) hj).1.subset fun w hw => hw.2
    refine (Set.finite_iUnion hE).subset fun w hw => ?_
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
    have hle : ∀ j, w.norm (x j) ≤ 1 := fun j => by
      by_cases hj : x j = 0
      · rw [hj, v042286 hPL w]
        exact zero_le_one
      · exact (hno j hj).le
    have h1 : (⨆ j, w.norm (x j)) = 1 := le_antisymm (Real.iSup_le hle zero_le_one)
      (le_ciSup_of_le (f := fun j => w.norm (x j)) (Set.finite_range _).bddAbove w271445 (hno w271445 hj0).ge)
    exact hw (by simp only [h1, Real.log_one])
  have w595136 : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hB := (w727006.2.2.1 _ w595136).1
  have w670538 : ∀ w : w877358 F, w ∉ {w : w877358 F | w.norm ((N : ℕ) : F) ≠ 1} → Real.log (w.bound N) = 0 := by
    intro w hw
    simp only [Set.mem_setOf_eq, not_not] at hw
    simp [w877358.bound, hw]
  set d : w877358 F → ℝ := fun w => lam w - Real.log (⨆ j, w.norm (x j)) with hd
  have w600512 : Function.support d ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    have := (h w).2
    rw [w670538 w hno] at this
    exact hw (abs_nonpos_iff.1 this)
  have w224255 : (Function.support fun w : w877358 F => Real.log (w.bound N)) ⊆ hB.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset]
    by_contra hno
    exact hw (w670538 w hno)
  have hsplit : (∑ᶠ w, lam w) = (∑ᶠ w, d w) + ∑ᶠ w : w877358 F, Real.log (⨆ j, w.norm (x j)) := by
    rw [← finsum_add_distrib ((hB.toFinset.finite_toSet).subset w600512) w704948]
    exact finsum_congr fun w => by simp [hd]
  have hsum : |∑ᶠ w, d w| ≤ 2 * finrank ℚ F * Real.log (N : ℕ) := by
    rw [← w727006.2.2.2.1 N, finsum_eq_sum_of_support_subset _ w600512, finsum_eq_sum_of_support_subset _ w224255]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (h w).2)
  rw [w727006.2.2.2.2 (Fin M) x hx, hsplit, ← sub_div, add_sub_cancel_right, abs_div, Nat.abs_cast]
  have w587115 : 0 ≤ Real.log (N : ℕ) := Real.log_nonneg (by exact_mod_cast N.one_le)
  rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (by exact_mod_cast hpos)]
    refine hsum.trans (le_of_eq ?_)
    rw [← Module.finrank_mul_finrank ℚ k F]
    push_cast
    ring

end w035312

open w035312 in
theorem w539724 : w035312 := by
  intro hPL w120795 w634891 w982678 w506240 w899486 G hBC k _ _ V A l M σ hl hσ w049594
  obtain ⟨q, s, 𝒜, w713276, hA⟩ := w120795 k V Unit fun _ => A
  choose a ha using hA ()
  obtain ⟨g, hg⟩ := w426947 w634891 𝒜
  have w452822 : ∀ x, x ∉ A.v843634 → w784698 x (A.eqn x) := fun x hx => not_not.1 hx
  have w036682 : ∀ i j x, σ j * a i = σ j * A.eqn x * (a i / A.eqn x) := fun i j x => by
    have he := A.w707000 x
    field_simp
  have w634888 : ∀ i j, ∀ x ∈ (𝒜.U i).1, w078076 x (σ j * a i) := fun i j x hx => by
    rw [w036682 i j x]
    have h := hσ j x
    rw [pow_one] at h
    exact (w461946 x).mul_mem h (ha i x hx).2.1
  have hunit : ∀ i, ∀ x ∈ (𝒜.U i).1, ∃ j, σ j * a i ≠ 0 ∧ w078076 x (σ j * a i)⁻¹ := fun i x hx => by
    obtain ⟨j, hj⟩ := w049594 x
    have h := hj.mul (ha i x hx)
    rw [← w036682 i j x] at h
    exact ⟨j, h.1, h.2.2⟩
  have w998640 : ∀ i, ∃ c : Fin M → V.K, (∀ j, ∀ x ∈ (𝒜.U i).1, w078076 x (c j)) ∧
      ∑ j, c j * (σ j * a i) = 1 := fun i => by
    obtain ⟨x, hx⟩ := w713276 i
    have : Nonempty (𝒜.U i).1 := ⟨⟨x, hx⟩⟩
    exact w234314 (𝒜.U i).2 (fun j => σ j * a i) (w634888 i) (hunit i)
  choose c hc w863149 using w998640
  choose w966260 hN1 using fun i => w506240 k V A l (𝒜.U i) (a i) s (𝒜.t i) hl (ha i) (𝒜.w817967 i)
    (v038148 (G g))
  choose N2 hN2 using fun i j => w982678 k V (Fin s) (𝒜.t i) (σ j * a i) ((𝒜.w817967 i _).1 (w634888 i j))
    (v038148 (G g))
  choose w447294 w360284 using fun i j => w982678 k V (Fin s) (𝒜.t i) (c i j) ((𝒜.w817967 i _).1 (hc i j))
    (v038148 (G g))
  obtain ⟨w219439, w285842⟩ : ∃ w219439 : ℕ+, w219439 = ∏ i, (w966260 i * ∏ j, (N2 i j * w447294 i j)) := ⟨_, rfl⟩
  have w110546 : ∀ i, w966260 i ∣ w219439 := fun i => w285842 ▸
    (dvd_mul_right _ _).trans (Finset.dvd_prod_of_mem (fun i => w966260 i * ∏ j, (N2 i j * w447294 i j)) (Finset.mem_univ i))
  have w306270 : ∀ i j, N2 i j * w447294 i j ∣ w219439 := fun i j => w285842 ▸
    (Finset.dvd_prod_of_mem (fun j => N2 i j * w447294 i j) (Finset.mem_univ j)).trans ((dvd_mul_left _ _).trans
      (Finset.dvd_prod_of_mem (fun i => w966260 i * ∏ j, (N2 i j * w447294 i j)) (Finset.mem_univ i)))
  obtain ⟨w970999, w081952, w819617⟩ := (w899486 k V).2.1 A
  obtain ⟨w778720, w934531, w056353⟩ := w733158 w899486 V 𝒜.τ 𝒜.independent (G g)
  let w749787 : Fin (q + 1) → Closeds V.X := fun i => ⟨((𝒜.U i).1 : Set V.X)ᶜ, (𝒜.U i).1.isOpen.isClosed_compl⟩
  have hZ2 : ∀ i, w749787 i ≠ ⊤ := fun i h => by
    obtain ⟨x, hx⟩ := w713276 i
    have hx' : x ∈ (w749787 i : Set V.X) := by
      rw [h, Closeds.coe_top]
      trivial
    exact hx' hx
  obtain ⟨Z, w512847, w776354⟩ := (w899486 k V).2.2 (Option (Option (Fin (q + 1))))
    (fun o => o.elim w970999 fun o' => o'.elim w778720 w749787) (by rintro (_ | _ | i); exacts [w081952, w934531, hZ2 i])
  refine ⟨Z, 2 ^ M * w219439 ^ 3, 2 * finrank ℚ k * Real.log ((2 ^ M * w219439 ^ 3 : ℕ+) : ℕ), w512847, ?_⟩
  intro F _ _ _ P w144009
  have hmem : ∀ i, P.pt ∈ (𝒜.U i).1 := fun i => by
    by_contra h
    exact w144009 (w776354 (some (some i)) h)
  have hsupp : P.pt ∉ A.v843634 := fun h => w144009 (w776354 none (w819617 h))
  have hgen : ¬ w536890 (G g) (P.v080867 ∘ 𝒜.τ) := by
    rintro ⟨H, w152520, w954584, hH⟩
    have hu := w056353 P.pt (fun h => w144009 (w776354 (some none) h)) H w152520 w954584
    have hτ : ∀ b, w078076 P.pt (𝒜.τ b) :=
      fun b => (𝒜.w817967 0 _).2 (Algebra.subset_adjoin ⟨_, rfl⟩) _ (hmem 0)
    exact (P.w603097.2 hu) ((w331018 P 𝒜.τ hτ H).2.trans hH)
  have w113067 := (hBC g k V q s 𝒜 hg F P hmem).resolve_left hgen
  have hE := w452822 _ hsupp
  have w928440 : ∀ j, w078076 P.pt (σ j) := fun j => by
    have h := (w461946 P.pt).mul_mem (hσ j P.pt) hE.2.2
    rwa [pow_one, mul_inv_cancel_right₀ (A.w707000 _)] at h
  have w225198 : ∀ w : w877358 F, 0 < ⨆ j, w.norm (P.v080867 (σ j)) ∧
      |l F P w - Real.log (⨆ j, w.norm (P.v080867 (σ j)))| ≤ Real.log (w.bound (2 ^ M * w219439 ^ 3)) := by
    intro w
    obtain ⟨i, hi⟩ := w686564 𝒜 P w hmem
    have hti := w113067 w i hi
    have w525770 : ∀ j, w078076 P.pt (𝒜.t i j) :=
      fun j => (𝒜.w817967 i _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hmem i)
    have hau : w784698 P.pt (a i) := by
      have h := (ha i _ (hmem i)).mul hE
      rwa [div_mul_cancel₀ _ (A.w707000 _)] at h
    have hpos : 0 < w.bound w219439 := zero_lt_one.trans_le ((hPL F).2.1 w w219439 1).1
    refine w896091 hPL l σ P w (a i) (c i) w219439 w928440 hau (fun j => hc i j _ (hmem i)) (w863149 i) ?_
      (fun j => ?_) (fun j => ?_)
    · exact (hN1 i F P w (hmem i) hsupp hti).trans
        (Real.log_le_log (zero_lt_one.trans_le ((hPL F).2.1 w _ 1).1) (w616715 hPL w (w110546 i)))
    · exact (hN2 i j F P w w525770 hti).2.trans
        (w616715 hPL w ((dvd_mul_right _ _).trans (w306270 i j)))
    · exact (w360284 i j F P w w525770 hti).2.trans
        (w616715 hPL w ((dvd_mul_left _ _).trans (w306270 i j)))
  exact ⟨fun w => (w225198 w).2, w131379 hPL (P.v080867 ∘ σ) (l F P) _ w225198⟩

end w439130.v875870
