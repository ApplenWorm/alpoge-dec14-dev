import P.M66628
import P.M05209

section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def v347674 (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

end w439130.v447140.v804606

end

end

section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

def w914830 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

end w439130.v447140.v804606

end

end

section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w006383 (g : Submodule K (Fin n → K) → Fin n → K) : ℕ → Submodule K (Fin n → K)
  | 0 => ⊥
  | k + 1 => w006383 g k ⊔ K ∙ g (w006383 g k)

omit [NumberField K] in
theorem w311873 (g : Submodule K (Fin n → K) → Fin n → K)
    (hg : ∀ U : Submodule K (Fin n → K), U ≠ ⊤ → g U ∉ U) :
    ∀ k ≤ n, Module.finrank K (w006383 g k) = k
  | 0, _ => finrank_bot K _
  | k + 1, hk => by
    have ih := w311873 g hg k (by omega)
    have w713276 : w006383 g k ≠ ⊤ := by
      intro h
      rw [h, finrank_top, Module.finrank_fin_fun] at ih
      omega
    have hy := hg _ w713276
    have hy0 : g (w006383 g k) ≠ 0 := fun h => hy (h ▸ Submodule.zero_mem _)
    have hinf : w006383 g k ⊓ K ∙ g (w006383 g k) = ⊥ :=
      disjoint_iff.mp ((Submodule.disjoint_span_singleton' hy0).mpr hy)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (w006383 g k) (K ∙ g (w006383 g k))
    rw [hinf, finrank_bot, add_zero, ih, finrank_span_singleton hy0] at h
    exact h

omit [NumberField K] in
theorem w809931 (g : Submodule K (Fin n → K) → Fin n → K) :
    ∀ k ≤ n, v347674 (fun i : Fin n => g (w006383 g i.val)) k = w006383 g k
  | 0, _ => by simp [v347674, w006383]
  | k + 1, hk => by
    have ih := w809931 g k (by omega)
    have hs : {j : Fin n | j.val < k + 1} = insert ⟨k, hk⟩ {j : Fin n | j.val < k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Fin.ext_iff]
      omega
    unfold v347674 at ih ⊢
    rw [hs, Set.image_insert_eq, Submodule.span_insert, ih, sup_comm]
    rfl

end w439130.v447140.v804606

end

end

section

noncomputable section
namespace w439130.v447140.v804606
open NumberField NumberField.mixedEmbedding Matrix Finset MeasureTheory
open scoped Classical Kronecker

section w806029

variable (K : Type) [Field K] [NumberField K] (n : ℕ)

def w729542 : (Fin n → K) →+ (index K × Fin n → ℝ) where
  toFun z p := (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1
  map_zero' := by funext p; simp
  map_add' z z' := by funext p; simp

theorem w134705 (z : Fin n → K) (p : index K × Fin n) :
    w729542 K n z p = (mixedEmbedding.stdBasis K).repr (mixedEmbedding K (z p.2)) p.1 := rfl

end w806029

section w615696

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

end w615696

end w439130.v447140.v804606

end

end

section

noncomputable section
namespace w439130.v447140.v804606
open Matrix MeasureTheory Finset

private theorem w964967 {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) =
      ENNReal.ofReal (|G.det|⁻¹ * ∏ p, (2 * ρ p)) := by
  have w557112 : LinearMap.det (Matrix.toLin' G) = G.det := LinearMap.det_toLin' G
  rw [Measure.addHaar_preimage_linearMap _ (by rwa [w557112]), Real.volume_pi_Ioo, w557112]
  have h2 : ∀ p, ρ p - -ρ p = 2 * ρ p := fun p => by ring
  simp only [h2]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => by linarith [hρ p]),
    ← ENNReal.ofReal_mul (by positivity), abs_inv]

theorem w497395 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] (G : Matrix ι ι ℝ)
    (hG : G.det ≠ 0) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(G *ᵥ y) p| < ρ p) → y = 0) :
    ∏ p, ρ p ≤ |G.det| * ZLattice.covolume L := by
  classical
  by_contra hlt
  push_neg at hlt
  set s : Set (ι → ℝ) := Matrix.toLin' G ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have w350140 : 0 < |G.det| := abs_pos.mpr hG
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have hcov := ZLattice.covolume_eq_measure_fundamentalDomain L volume hF
  have w549770 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have w599514 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume L) := by
    rw [hcov, measureReal_def, ENNReal.ofReal_toReal w549770]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' G)
  have w933151 := ZLattice.covolume_pos L volume
  have w501449 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, w964967 G hG ρ hρ, w599514, Module.finrank_fintype_fun_eq_card,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul w933151.le,
      ENNReal.ofReal_lt_ofReal_iff (mul_pos (inv_pos.2 w350140)
          (prod_pos fun p _ => by linarith [hρ p])),
      prod_mul_distrib, prod_const, card_univ]
    have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
    have h3 : ZLattice.covolume L < |G.det|⁻¹ * ∏ p, ρ p := by
      rw [lt_inv_mul_iff₀ w350140]
      exact hlt
    calc ZLattice.covolume L * 2 ^ Fintype.card ι < (|G.det|⁻¹ * ∏ p, ρ p) * 2 ^ Fintype.card ι :=
          mul_lt_mul_of_pos_right h3 h2
      _ = |G.det|⁻¹ * (2 ^ Fintype.card ι * ∏ p, ρ p) := by ring
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv w501449
  apply hx0
  have w046396 : ∀ p, |(G *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 w046396)

end w439130.v447140.v804606

end

end

section

noncomputable section
namespace w439130.v447140.v804606
open Finset Matrix

theorem w453008 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (t : Fin n → ℂ) (r : Fin n) :
    (M *ᵥ ∑ i, t i • x i) r = ∑ i, t i * (M *ᵥ x i) r := by
  simp [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply]

theorem w139633 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ p ∈ S, ∀ t : Fin n → ℂ, (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤ ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
  classical
  have hjn : S.card - 1 < n := by
    have h1 := S.card_le_univ
    have h2 := hS.card_pos
    simp only [Fintype.card_fin] at h1
    omega
  let u : S → (Fin (S.card - 1) → ℂ) := fun r l => (M *ᵥ x (Fin.castLE hjn.le l)) r
  have w578199 : ¬ LinearIndependent ℂ u := by
    intro hli
    have h := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at h
    have h2 := hS.card_pos
    omega
  obtain ⟨c, hc, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp w578199
  haveI : Nonempty S := hS.to_subtype
  obtain ⟨p, hp⟩ := Finite.exists_max (fun r : S => ‖c r‖)
  let c' : Fin n → ℂ := fun r => if h : r ∈ S then c ⟨r, h⟩ else 0
  have w715860 : c' p = c p := by simp [c', p.2]
  have hcp : c p ≠ 0 := by
    intro h0
    have h := hp r₀
    rw [h0, norm_zero] at h
    exact hr₀ (norm_le_zero_iff.mp h)
  have hmax : ∀ r ∈ S, ‖c' r‖ ≤ ‖c' p‖ := by
    intro r hr
    have h := hp ⟨r, hr⟩
    simpa [c', hr, p.2] using h
  have hinner : ∀ i : Fin n, i.val < S.card - 1 → ∑ r ∈ S, c' r * (M *ᵥ x i) r = 0 := by
    intro i hi
    have h := congrFun hc ⟨i.val, hi⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at h
    rw [← Finset.sum_coe_sort S]
    convert h using 2 with r
    simp [c', r.2]
  refine ⟨p, p.2, fun t ht => ?_⟩
  have hrel : ∑ r ∈ S, c' r * (M *ᵥ ∑ i, t i • x i) r = 0 := by
    simp_rw [w453008, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val < S.card - 1
    · calc ∑ r ∈ S, c' r * (t i * (M *ᵥ x i) r) = t i * ∑ r ∈ S, c' r * (M *ᵥ x i) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        _ = 0 := by rw [hinner i hi, mul_zero]
    · simp [ht i (by omega)]
  have hsplit := Finset.add_sum_erase S (fun r => c' r * (M *ᵥ ∑ i, t i • x i) r) p.2
  rw [hrel] at hsplit
  have hneg : c' p * (M *ᵥ ∑ i, t i • x i) p =
      -∑ r ∈ S.erase p, c' r * (M *ᵥ ∑ i, t i • x i) r := by
    linear_combination hsplit
  have key : ‖c' p‖ * ‖(M *ᵥ ∑ i, t i • x i) p‖ ≤
      ‖c' p‖ * ∑ r ∈ S.erase p, ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    rw [← norm_mul, hneg, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hmax r (Finset.mem_of_mem_erase hr)) (norm_nonneg _)
  exact le_of_mul_le_mul_left key (norm_pos_iff.mpr (by rwa [w715860]))

theorem w708133 {n : ℕ} (A : Fin n → ℝ) (k : ℕ)
    (hA : ∀ j : Fin n, k ≤ j.val → A j ≤ ∑ i : Fin n, if i.val < j.val then A i else 0)
    (j : Fin n) (hkj : k ≤ j.val) :
    A j ≤ 2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
  have hB : ∀ m, k ≤ m → m ≤ n → (∑ i : Fin n, if i.val < m then A i else 0) ≤
      2 ^ (m - k) * ∑ i : Fin n, if i.val < k then A i else 0 := by
    intro m w815056
    induction m, w815056 using Nat.le_induction with
    | base => intro _; simp
    | succ m w815056 ih =>
      intro hmn
      have hm : m < n := by omega
      have w220495 : ∀ i : Fin n, (if i.val < m + 1 then A i else 0) =
          (if i.val < m then A i else 0) + (if i = ⟨m, hm⟩ then A i else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have h2 : i ≠ ⟨m, hm⟩ := fun h => by subst h; simp at h1
          simp [h1, h2, show i.val < m + 1 by omega]
        · by_cases h3 : i.val = m
          · have h4 : i = ⟨m, hm⟩ := Fin.ext h3
            subst h4
            simp
          · have h2 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
            simp [h1, h2, show ¬ i.val < m + 1 by omega]
      have hsplit : (∑ i : Fin n, if i.val < m + 1 then A i else 0) =
          (∑ i : Fin n, if i.val < m then A i else 0) + A ⟨m, hm⟩ := by
        rw [Finset.sum_congr rfl (fun i _ => w220495 i), Finset.sum_add_distrib]
        simp
      have h1 : A ⟨m, hm⟩ ≤ ∑ i : Fin n, if i.val < m then A i else 0 := hA ⟨m, hm⟩ w815056
      have h2 := ih (by omega)
      rw [hsplit, show m + 1 - k = m - k + 1 by omega, pow_succ]
      nlinarith [h1, h2]
  exact (hA j hkj).trans (hB j.val hkj j.isLt.le)

theorem w635485 : w914830 := by
  intro n M x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Equiv.refl _, fun _ _ _ j => j.elim0⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  classical
  have w424931 := fun S hS => w139633 M x S hS
  let f : Finset (Fin n) → Fin n := fun S => if hS : S.Nonempty then (w424931 S hS).choose else 0
  have hf : ∀ S : Finset (Fin n), S.Nonempty → f S ∈ S ∧ ∀ t : Fin n → ℂ,
      (∀ i : Fin n, S.card - 1 ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (f S)‖ ≤ ∑ r ∈ S.erase (f S), ‖(M *ᵥ ∑ i, t i • x i) r‖ := by
    intro S hS
    simp only [f, dif_pos hS]
    exact (w424931 S hS).choose_spec
  let g : ℕ → Finset (Fin n) := fun m =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ T => T.erase (f T)) m
  have hgs : ∀ m, g (m + 1) = (g m).erase (f (g m)) := fun _ => rfl
  have w935519 : ∀ m, (g m).card = n - m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [hgs]
      by_cases w713276 : (g m).Nonempty
      · rw [Finset.card_erase_of_mem (hf _ w713276).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at w713276
        rw [w713276] at ih ⊢
        simp only [Finset.erase_empty, Finset.card_empty] at ih ⊢
        omega
  have w016222 : Antitone g := antitone_nat_of_succ_le fun m => by
    rw [hgs]; exact Finset.erase_subset _ _
  let π₀ : Fin n → Fin n := fun j => f (g (n - 1 - j.val))
  have w713276 : ∀ j : Fin n, (g (n - 1 - j.val)).Nonempty := by
    intro j; rw [← Finset.card_pos, w935519]; omega
  have hmem : ∀ j : Fin n, π₀ j ∈ g (n - 1 - j.val) := fun j => (hf _ (w713276 j)).1
  have hnext : ∀ j : Fin n, g (n - j.val) = (g (n - 1 - j.val)).erase (π₀ j) := by
    intro j
    rw [show n - j.val = (n - 1 - j.val) + 1 by omega]
  have hlt : ∀ i j : Fin n, i.val < j.val → π₀ i ∈ g (n - j.val) := fun i j h =>
    w016222 (show n - j.val ≤ n - 1 - i.val by omega) (hmem i)
  have hinj : Function.Injective π₀ := by
    intro i j hij
    by_contra hij'
    rcases Nat.lt_or_gt_of_ne (fun h => hij' (Fin.ext h)) with h | h
    · have h' := hlt i j h
      rw [hij, hnext j] at h'
      exact (Finset.mem_erase.mp h').1 rfl
    · have h' := hlt j i h
      rw [← hij, hnext i] at h'
      exact (Finset.mem_erase.mp h').1 rfl
  have himage : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).image π₀ = g (n - j.val) := by
    intro j
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact hlt i j (Finset.mem_filter.mp hi).2
    · rw [w935519, Finset.card_image_of_injective _ hinj, Fin.card_filter_val_lt]
      omega
  have hsum : ∀ (a : Fin n → ℝ) (j : Fin n),
      ∑ r ∈ g (n - j.val), a r = ∑ i : Fin n, if i.val < j.val then a (π₀ i) else 0 := by
    intro a j
    rw [← himage j, Finset.sum_image hinj.injOn, Finset.sum_filter]
  have w908846 : ∀ (j : Fin n) (t : Fin n → ℂ), (∀ i : Fin n, j.val ≤ i.val → t i = 0) →
      ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ i : Fin n, if i.val < j.val then ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖ else 0 := by
    intro j t ht
    have hc : (g (n - 1 - j.val)).card - 1 = j.val := by rw [w935519]; omega
    have h : ‖(M *ᵥ ∑ i, t i • x i) (π₀ j)‖ ≤
        ∑ r ∈ (g (n - 1 - j.val)).erase (π₀ j), ‖(M *ᵥ ∑ i, t i • x i) r‖ :=
      (hf _ (w713276 j)).2 t (by rw [hc]; exact ht)
    rw [← hnext j, hsum (fun r => ‖(M *ᵥ ∑ l, t l • x l) r‖) j] at h
    exact h
  refine ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.mp hinj), ?_⟩
  intro k t ht j hkj
  exact w708133 (fun i => ‖(M *ᵥ ∑ l, t l • x l) (π₀ i)‖) k
    (fun j' hj' => w908846 j' t (fun i hi => ht i (by omega))) j hkj

end w439130.v447140.v804606

end

end
