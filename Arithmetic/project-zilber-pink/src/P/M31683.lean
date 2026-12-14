import Mathlib
import P.M78877
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w399838.M.v129527
open w581521.w397618 MvPolynomial

theorem w566210 {K Y : Type} [Field K] : ∀ (r : ℕ) (f : Fin r → Y → K), LinearIndependent K f →
    ∃ y : Fin r → Y, (Matrix.of fun i j => f i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | r + 1, f, hf => by
    obtain ⟨y, hy⟩ := w566210 r (fun i => f (Fin.castSucc i)) (hf.comp _ (Fin.castSucc_injective r))
    let c : Fin (r + 1) → K := fun i => (-1) ^ (i + Fin.last r : ℕ) *
      (Matrix.of fun a b => f (i.succAbove a) (y b)).det
    have hc : c (Fin.last r) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      simpa [Fin.succAbove_last] using hy
    have hg : (∑ i, c i • f i) ≠ 0 := fun h => hc (Fintype.linearIndependent_iff.1 hf c h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    refine ⟨Fin.snoc (α := fun _ => Y) y x, ?_⟩
    rw [Matrix.det_succ_column _ (Fin.last r)]
    convert hx using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Matrix.of fun i j => f i (Fin.snoc (α := fun _ => Y) y x j)).submatrix i.succAbove
        (Fin.last r).succAbove = Matrix.of fun a b => f (i.succAbove a) (y b) := by
      ext a b; simp [Fin.succAbove_last]
    rw [hs]; simp only [Matrix.of_apply, Fin.snoc_last]; ring

theorem w597755 {K Y ι : Type} [Field K] [Fintype ι] (v : ι → Y → K) :
    ∃ (r : ℕ) (σ : Fin r → ι), LinearIndependent K (fun j => v (σ j)) ∧ Function.Injective σ ∧
      ∀ c, v c ∈ Submodule.span K (Set.range fun j => v (σ j)) := by
  obtain ⟨b, hb, w217862, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  have hmem : ∀ j : Fin (Fintype.card b), ∃ c, v c = ((e.symm j : b) : Y → K) := fun j => hb (e.symm j).2
  choose σ hσ using hmem
  have hvs : (fun j => v (σ j)) = fun j => ((e.symm j : b) : Y → K) := funext hσ
  have w382661 : LinearIndependent K fun j => v (σ j) := by
    rw [hvs]; exact hli.comp _ e.symm.injective
  refine ⟨_, σ, w382661, fun i j h => w382661.injective (by simp only [h]), fun c => ?_⟩
  have hr : Set.range (fun j => v (σ j)) = b := by
    rw [hvs]; ext u; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  rw [hr, w217862]; exact Submodule.subset_span ⟨c, rfl⟩

theorem w470121 {V : ValuationSubring ℂ} {x y : ℂ} (hx : V.valuation x ≤ 1) (hy : V.valuation y < 1) :
    V.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem w147841 {n : ℤ} {p : ℕ} (hp : p.Prime) (h0 : n ≠ 0) (hn : |n| < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have hle : ∀ k : ℤ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (intCast_mem V k)
  refine le_antisymm (hle n) (not_lt.1 fun hlt => ?_)
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnd : ¬ p ∣ n.natAbs := fun hd => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd
      have h2 : (n.natAbs : ℤ) < p := by rw [Int.natCast_natAbs]; exact hn
      omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * n : ℤ) : ℂ) = 1 := by rw [huw]; simp
  have h2 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ (w470121 (hle u) (by exact_mod_cast hV)) (w470121 (hle w) hlt)
  rw [h1, Valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem w151718 {y : ℂ} (h : IsIntegral ℤ y) (V : ValuationSubring ℂ) : y ∈ V := by
  have h' : IsIntegral (V.valuation.integer) y := h.tower_top
  have := (Valuation.integer.integers V.valuation).mem_of_integral h'
  exact (V.valuation_le_one_iff _).1 this

theorem w831718 {R : ℕ} {z : ℂ} (hz : w123946 R z) {p : ℕ} (hp : p.Prime) (w718960 : R < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : z ∈ V := by
  obtain ⟨P, hP0, -, hPc, hPz⟩ := hz
  have hlc : V.valuation (P.leadingCoeff : ℂ) = 1 :=
    w147841 hp (Polynomial.leadingCoeff_ne_zero.2 hP0) (lt_of_le_of_lt (hPc P.natDegree) (by exact_mod_cast w718960)) V hV
  have hmem : P.leadingCoeff • z ∈ V := w151718 (isIntegral_leadingCoeff_smul (p := P) (x := z) hPz) V
  rw [zsmul_eq_mul, ← V.valuation_le_one_iff, Valuation.map_mul, hlc, one_mul] at hmem
  exact (V.valuation_le_one_iff _).1 hmem

theorem w051513 {R : ℕ} {z : ℂ} (h : w123946 R z) : z ∈ w340002 := by
  obtain ⟨P, hP0, -, -, hPz⟩ := h
  have : IsAlgebraic ℤ z := ⟨P, hP0, hPz⟩
  exact (this.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

section
variable {T : w534253}

theorem w723352 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 := T.ind {f} ((linearIndepOn_singleton_iff w340002).2 hf)
  exact (linearIndepOn_singleton_iff ℂ).1 h1 (funext fun x => h x)

theorem w380341 {κ : Type} (z : κ → T.R) (x : T.X) (P : MvPolynomial κ w340002) :
    T.ev x (aeval z P) = aeval (fun i => T.ev x (z i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem w998392 {κ : Type} {Q : MvPolynomial κ w340002} {j : ℕ} (hQ : Q.IsHomogeneous j) (c : ℂ) (w : κ → ℂ) :
    aeval (c • w) Q = c ^ j * aeval w Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : m.degree = j := by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, w795580]; ring

theorem w208530 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.v593690 1 (z i)) {Q : MvPolynomial κ w340002} {j : ℕ}
    (hQ : Q.IsHomogeneous j) : T.v593690 j (aeval z Q) := by
  intro s x
  show T.ev (s • x) (aeval z Q) = s.1 ^ j * T.ev x (aeval z Q)
  rw [w380341, w380341]
  have : (fun i => T.ev (s • x) (z i)) = s.1 • fun i => T.ev x (z i) := by
    funext i; simpa [Pi.smul_apply] using hz i s x
  rw [this, w998392 hQ]

theorem w024465 {κ : Type} (z : κ → T.R) (hz : ∀ i, T.v593690 1 (z i)) (d : ℕ) (P : MvPolynomial κ w340002)
    (h : T.v593690 d (aeval z P)) : aeval z P = aeval z (homogeneousComponent d P) := by
  classical
  set N := max P.totalDegree d + 1 with hN
  have hP : P = ∑ j ∈ Finset.range N, homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj hj'
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← sub_eq_zero]
  refine w723352 _ fun x => ?_
  have hsum : ∀ y, T.ev y (aeval z P) =
      ∑ j ∈ Finset.range N, T.ev y (aeval z (homogeneousComponent j P)) := by
    intro y; conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  have w890153 : ∀ j (s : ℂˣ), T.ev (s • x) (aeval z (homogeneousComponent j P)) =
      s.1 ^ j * T.ev x (aeval z (homogeneousComponent j P)) :=
    fun j s => w208530 z hz (homogeneousComponent_isHomogeneous j P) s x
  have key : ∀ s : ℂ, s ≠ 0 → ∑ j ∈ Finset.range N,
      T.ev x (aeval z (homogeneousComponent j P)) * (s ^ j - s ^ d) = 0 := by
    intro s hs
    have h1 : T.ev (Units.mk0 s hs • x) (aeval z P) = s ^ d * T.ev x (aeval z P) := h (Units.mk0 s hs) x
    rw [hsum, hsum] at h1
    simp only [w890153, Units.val_mk0] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (T.ev x (aeval z (homogeneousComponent j P))) * (Polynomial.X ^ j - Polynomial.X ^ d)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun s (hs : s ≠ 0) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact key s hs
  have hc0 : ∀ j ∈ Finset.range N, j ≠ d → T.ev x (aeval z (homogeneousComponent j P)) = 0 := by
    intro j hj w080892
    have h2 := congrArg (fun q => Polynomial.coeff q j) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, w080892, hj, mul_sub] using h2
  have hd : d ∈ Finset.range N := by simp only [Finset.mem_range, N]; omega
  rw [map_sub, hsum x, Finset.sum_eq_single d (fun j hj w080892 => hc0 j hj w080892) (fun h => absurd hd h)]
  exact sub_self _

end

def w068187 (κ : Type) [Fintype κ] (d : ℕ) : Finset (κ →₀ ℕ) := by
  classical exact ((Finset.univ : Finset (κ → Fin (d + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)).filter fun c => c.degree = d

theorem w184102 {κ : Type} [Fintype κ] {d : ℕ} {c : κ →₀ ℕ} : c ∈ w068187 κ d ↔ c.degree = d := by
  classical
  unfold w068187
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  · have : c i ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i; simp

theorem w416364 {κ : Type} [Fintype κ] (d : ℕ) : (w068187 κ d).card ≤ (d + 1) ^ Fintype.card κ := by
  classical
  unfold w068187
  refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
  simp

theorem w400764 {κ : Type} [Fintype κ] (d : ℕ) (P : MvPolynomial κ w340002) :
    homogeneousComponent d P = ∑ c ∈ w068187 κ d, monomial c (P.coeff c) := by
  classical
  ext c'
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : c'.degree = d
  · rw [if_pos h, if_pos (w184102.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (w184102.1 h'))]

theorem w010031 {R : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ R) (w : κ → ℂ) (hw : ∀ k, w123946 R (w k))
    (c : κ →₀ ℕ) (hc : ∀ k, c k ≤ R) : w123946 (w060607.w857491^[8] R) (c.prod fun k n => w k ^ n) := by
  have w462571 : ∀ k, w123946 (w060607.w857491^[4] R) (w k ^ c k) := by
    intro k
    have := w060607.w924825 (s := Finset.range (c k)) (f := fun _ => w k) (by simpa using hc k) (fun _ _ => hw k)
    simpa using this
  have := w060607.w924825 (s := c.support) (f := fun k => w k ^ c k) (R := w060607.w857491^[4] R)
    ((Finset.card_le_univ _).trans (hκ.trans (w060607.w180749 4 R))) (fun k _ => w462571 k)
  simpa [Finsupp.prod, ← Function.iterate_add_apply] using this

theorem w873172 {R r : ℕ} (hB : w524132 R) (hr : r ≤ w060607.w857491 R) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i j, w123946 (w060607.w857491^[8] R) (M i j)) : w123946 (w060607.w857491^[20] R) M.det := by
  have h2 : ∀ k, 2 ≤ w060607.w857491^[k] R := fun k => le_trans (by unfold w524132 at hB; omega) (w060607.w180749 k R)
  rw [Matrix.det_apply]
  have w728137 : ∀ τ : Equiv.Perm (Fin r), w123946 (w060607.w857491^[12] R) (∏ i, M (τ i) i) := by
    intro τ
    have := w060607.w924825 (s := Finset.univ) (f := fun i => M (τ i) i) (R := w060607.w857491^[8] R)
      (by simpa using hr.trans (w060607.w761155 (k := 1) (l := 8) (by norm_num) R)) (fun i _ => hM _ _)
    simpa [← Function.iterate_add_apply] using this
  have w220495 : ∀ τ : Equiv.Perm (Fin r), w123946 (w060607.w857491^[16] R) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := by
    intro τ
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : w123946 (w060607.w857491^[12] R) (((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      refine w060607.w511838 ?_ (le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12))
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
        simp only [Units.val_one, Units.val_neg, abs_neg, abs_one] <;>
        exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12)
    have := w060607.w722621 hs (w728137 τ) (h2 12)
    simpa [← Function.iterate_add_apply] using this
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤ w060607.w857491^[16] R := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (w060607.w414567 r).trans ((w060607.w369498 hr).trans (w060607.w761155 (by norm_num : 2 ≤ 16) R))
  have := w060607.w430289 (s := Finset.univ) (R := w060607.w857491^[16] R) (f := fun τ => Equiv.Perm.sign τ • ∏ i, M (τ i) i)
    hcard (fun τ _ => w220495 τ)
  simpa [← Function.iterate_add_apply] using this

theorem w789149 {F : ℕ → ℕ} (g : w265480 F) : w250404 F := by
  classical
  intro T m R hM d hd X hX H p hp w718960 V hV a hda w573381
  obtain ⟨hB, hκ, -⟩ := hM
  have hA : ∀ k ≤ 16384, w060607.w857491^[k] R ≤ F R := fun k hk =>
    (w060607.w461592 hB hk).trans ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le)
      (by norm_num : 1 ≤ 9) R).trans (g.le R))
  have w467552 : R < p := lt_of_le_of_lt (hA 0 (by norm_num) : R ≤ F R) w718960
  have w789970 : ∀ x ∈ X, ∀ i, w123946 R (T.ev x (m.z i)) := fun x hx i => hX x hx (i, ())
  have hqb : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ w340002 := fun x hx i => w051513 (w789970 x hx i)
  have w050157 : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ V := fun x hx i => w831718 (w789970 x hx i) hp w467552 V hV
  have hadj : ∀ b : m.A V ⊤, b.1 ∈ Algebra.adjoin w340002 (Set.range m.z) := by
    intro b
    have hle : m.A V ⊤ ≤ (Algebra.adjoin w340002 (Set.range m.z)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, -, rfl⟩; exact Subalgebra.algebraMap_mem _ q
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle b.2
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ w340002, aeval m.z P = a.1 := by
    have := hadj a
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have w513159 := w024465 m.z m.w617143 d P (by rw [hP]; exact hda)
  have haM : a.1 = ∑ c ∈ w068187 m.κ d, algebraMap w340002 T.R (P.coeff c) * m.v454453 c := by
    rw [← hP, w513159, w400764, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aeval_monomial]; rfl
  have hcle : ∀ c ∈ w068187 m.κ d, ∀ k, c k ≤ R := by
    intro c hc k
    have : c k ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [w184102.1 hc] at this; omega
  let w619114 : X → m.κ → w340002 := fun x i => ⟨T.ev x.1 (m.z i), hqb x.1 x.2 i⟩
  let w393737 : w068187 m.κ d → X → w340002 := fun c x => c.1.prod fun i k => w619114 x i ^ k
  have hvf : ∀ c x, algebraMap w340002 ℂ (w393737 c x) = T.ev x.1 (m.v454453 c.1) := by
    intro c x
    simp only [w393737, w534253.w558391.v454453, Finsupp.prod, map_prod, map_pow]
    rfl
  let va : X → w340002 := fun x => ∑ c : w068187 m.κ d, P.coeff c.1 * w393737 c x
  have hva : ∀ x : X, algebraMap w340002 ℂ (va x) = T.ev x.1 a.1 := by
    intro x
    rw [haM, ← Finset.sum_coe_sort (w068187 m.κ d) (fun c => algebraMap w340002 T.R (P.coeff c) * m.v454453 c),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, hvf, AlgHom.commutes]
  obtain ⟨r, σ, hli, hσ, w477261⟩ := w597755 (K := w340002) (Y := X) w393737
  obtain ⟨y, hy⟩ := w566210 r (fun j => w393737 (σ j)) hli
  have hmem : va ∈ Submodule.span w340002 (Set.range fun j => w393737 (σ j)) := by
    have : va = ∑ c : w068187 m.κ d, P.coeff c.1 • w393737 c := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, va]
    rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (w477261 c)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun w340002).1 hmem
  have w107972 : ∀ x, va x = ∑ i, μ i * w393737 (σ i) x := fun x => by
    rw [← hμ]; simp [Finset.sum_apply]
  set f : T.R := a.1 - ∑ i, algebraMap w340002 T.R (μ i) * m.v454453 (σ i).1 with hf
  have w350991 : ∀ c, m.v454453 c ∈ Algebra.adjoin w340002 (Set.range m.z) := by
    intro c; unfold w534253.w558391.v454453 Finsupp.prod
    exact Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _
  have w001313 : ∀ c ∈ w068187 m.κ d, T.v593690 d (m.v454453 c) := by
    intro c hc
    have := w208530 m.z m.w617143 (isHomogeneous_monomial (1 : w340002) (w184102.1 hc))
    rwa [aeval_monomial, map_one, one_mul] at this
  have hfix : f ∈ T.v062926 m.Γ := (m.full f).2 (Subalgebra.sub_mem _ (hadj a)
    (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (w350991 _)))
  have hDf : T.v593690 d f := by
    intro s x
    show T.ev (s • x) f = s.1 ^ d * T.ev x f
    have ha' : T.ev (s • x) a.1 = s.1 ^ d * T.ev x a.1 := hda s x
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [ha', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T.ev (s • x) (m.v454453 (σ i).1) = s.1 ^ d * T.ev x (m.v454453 (σ i).1) from w001313 _ (σ i).2 s x]
    ring
  have w307406 : ∀ x ∈ X, T.ev x f = 0 := by
    intro x hx
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [← hva ⟨x, hx⟩, w107972 ⟨x, hx⟩, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hvf]
  set M : Matrix (Fin r) (Fin r) w340002 := Matrix.of fun i j => w393737 (σ i) (y j) with w357003
  have hvm : Matrix.vecMul μ M = fun j => va (y j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    rw [w107972]
  have w557112 : IsUnit M.det := isUnit_iff_ne_zero.2 hy
  have w724914 : μ = Matrix.vecMul (fun j => va (y j)) M⁻¹ := by
    rw [← hvm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ w557112, Matrix.vecMul_one]
  have w262441 : ∀ i j, algebraMap w340002 ℂ (M i j) = (σ i).1.prod fun k n => T.ev (y j).1 (m.z k) ^ n := by
    intro i j
    simp only [M, Matrix.of_apply, w393737, Finsupp.prod, map_prod, map_pow]
    rfl
  have w940844 : ∀ i j, algebraMap w340002 ℂ (M i j) ∈ V := by
    intro i j
    rw [w262441]
    simp only [Finsupp.prod]
    exact prod_mem fun k _ => pow_mem (w050157 _ (y j).2 k) _
  have hr : r ≤ w060607.w857491 R := by
    have h1 : r ≤ (w068187 m.κ d).card := by
      simpa using Fintype.card_le_of_injective σ hσ
    exact h1.trans ((w416364 d).trans (w060607.v049081 (by omega) (by omega)))
  have w168983 : w123946 (w060607.w857491^[20] R) (M.map (algebraMap w340002 ℂ)).det := by
    refine w873172 hB hr _ fun i j => ?_
    rw [Matrix.map_apply, w262441]
    exact w010031 hκ _ (fun k => w789970 _ (y j).2 k) _ (hcle _ (σ i).2)
  have hδ : algebraMap w340002 ℂ M.det = (M.map (algebraMap w340002 ℂ)).det := RingHom.map_det _ _
  have w108570 : (algebraMap w340002 ℂ M.det)⁻¹ ∈ V := by
    rw [hδ]
    exact w831718 (w060607.w128281 w168983) hp (lt_of_le_of_lt (hA 20 (by norm_num)) w718960) V hV
  have hinv : ∀ i j, algebraMap w340002 ℂ (M⁻¹ i j) ∈ V := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀]
    refine mul_mem w108570 ?_
    let w704916 : Matrix (Fin r) (Fin r) V.toSubring := Matrix.of fun i j => ⟨_, w940844 i j⟩
    have h1 : (algebraMap w340002 ℂ).mapMatrix M = V.toSubring.subtype.mapMatrix w704916 := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (algebraMap w340002 ℂ) M) i) j
    rw [h1, ← RingHom.map_adjugate] at h2
    have h3 : algebraMap w340002 ℂ (M.adjugate i j) = (w704916.adjugate i j : ℂ) := h2
    rw [h3]; exact (w704916.adjugate i j).2
  have w624881 : ∀ i, V.valuation (algebraMap w340002 ℂ (μ i)) < 1 := by
    intro i
    rw [w724914]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [mul_comm]
    refine w470121 ((V.valuation_le_one_iff _).2 (hinv j i)) ?_
    rw [hva]; exact w573381 _ (y j).2
  have hfin : a.1 = ∑ i, algebraMap w340002 T.R (μ i) * m.v454453 (σ i).1 := sub_eq_zero.1 (H f hfix hDf w307406)
  have w745861 : ∀ c, m.v454453 c ∈ m.A V ⊤ := by
    intro c; unfold w534253.w558391.v454453 Finsupp.prod
    exact Subring.prod_mem _ fun k _ =>
      Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self k))) _
  have w970366 : ∀ i, algebraMap w340002 T.R (μ i) ∈ m.A V ⊤ := fun i =>
    Subring.subset_closure (Or.inl ⟨μ i, ⟨(V.valuation_le_one_iff _).1 (w624881 i).le, by simp⟩, rfl⟩)
  have hsum : a = ∑ i, (⟨_, w970366 i⟩ : m.A V ⊤) * ⟨_, w745861 (σ i).1⟩ := by
    apply Subtype.ext; rw [hfin]; push_cast; rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨μ i, w624881 i, rfl⟩)

theorem w547987 {F : ℕ → ℕ} (g : w265480 F) : w250404 (w733626 F) := by
  intro T m R hM d hd X hX H p hp w718960
  have w759487 : id ≤ F := fun n =>
    (Function.id_le_iterate_of_id_le (fun k => (lt_ack_right 6 k).le) 9 n).trans (g.le n)
  exact w789149 g T m R hM d hd X hX H p hp
    (lt_of_le_of_lt (Function.monotone_iterate_of_id_le w759487 (by norm_num : 1 ≤ 99) R : F R ≤ w733626 F R) w718960)

end w399838.M.v129527
