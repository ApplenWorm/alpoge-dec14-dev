module
public import P.M11172
public import P.M46418

@[expose] public section

noncomputable section
namespace w387988.w430892
open Finset MvPolynomial w439130.V.w618655

namespace w114374

section Bounds
variable {G G' : ℕ → ℕ}

theorem w331226 (hG : w767388 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem w496146 (hG : w767388 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w331226 hG _).le

theorem w877084 (hG : w767388 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := w331226 hG (G^[n] b)
    omega

theorem w967015 (w513829 : v383889 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    w496146 w513829.1 g (by have := w877084 w513829.1 g 99; omega)
  have h3 : w126701 G g ≤ G' g := by simpa using w513829.2 g
  exact h2.trans h3

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, w000881⟩ := h
  exact ⟨H, hH, ⟨w795580.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, w000881⟩

theorem w326829 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ}
    (h : w913216 g w x) (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := h
  exact ⟨a, b, ⟨ha.1.trans hg, ha.2.trans (Nat.pow_le_pow_right two_pos hg)⟩,
    ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, h0, he⟩

theorem w705966 (hG : w767388 G) {g n D m : ℕ} (hn : n ≤ G g) (hD : D ≤ G g) (hm : m ≤ g) :
    n * (D + 1) ^ m + 1 ≤ G (G g) := by
  have hg : g ≤ G g := (w331226 hG g).le
  have hpos : 1 ≤ (G g + 1) ^ g := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc n * (D + 1) ^ m + 1 ≤ G g * (G g + 1) ^ g + 1 := by
        gcongr
        omega
    _ ≤ (G g + 1) ^ (g + 1) := by rw [pow_succ]; nlinarith
    _ ≤ (G g + 2) ^ (G g + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G g) := hG.2 _

end Bounds

theorem w894566 {R ι : Type} [CommSemiring R] [Fintype ι]
    {P : MvPolynomial ι R} {D : ℕ} (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : ι => range (D + 1)).card := by
        refine card_le_card_of_injOn (fun d i => d i) (fun d hd => ?_) fun d _ d' _ w223204 => ?_
        · simp only [mem_coe, Fintype.mem_piFinset, mem_range]
          exact fun i => Nat.lt_succ_of_le ((le_degreeOf_of_mem_support i (mem_coe.mp hd)).trans
            ((degreeOf_le_totalDegree P i).trans h))
        · exact DFunLike.ext d d' (congrFun w223204)
    _ = (D + 1) ^ Fintype.card ι := by simp

section Relation
variable {K ι : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K}

open Classical in
def w326994 (W : Polynomial (MvPolynomial ι κ)) : Finset K :=
  (range W.natDegree).biUnion fun k => (W.coeff k).support.image fun d => ((W.coeff k).coeff d : K)

theorem w622865 {W : Polynomial (MvPolynomial ι κ)} {k : ℕ}
    {d : ι →₀ ℕ} (hk : k < W.natDegree) (hd : d ∈ (W.coeff k).support) :
    ((W.coeff k).coeff d : K) ∈ w326994 W := by
  classical
  unfold w326994
  exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩

theorem w158092 {W : Polynomial (MvPolynomial ι κ)} {a : K}
    (ha : a ∈ w326994 W) :
    ∃ k < W.natDegree, ∃ d, ((W.coeff k).coeff d : K) = a := by
  classical
  unfold w326994 at ha
  simp only [mem_biUnion, mem_range, mem_image] at ha
  obtain ⟨k, hk, d, -, rfl⟩ := ha
  exact ⟨k, hk, d, rfl⟩

theorem w832736 {F : Type} [Field F] {y : ι → K} {ρ : K}
    {W : Polynomial (MvPolynomial ι κ)} (hW : W.Monic)
    (hρ : W.eval₂ (aeval y).toRingHom ρ = 0) (z : w439130.V.v294081 K F)
    (hSA : ∀ a ∈ w326994 W, a ∈ z.A) (hy : ∀ i, y i ∈ z.A) (w574023 : ρ ∈ z.A)
    (w : AbsoluteValue F ℝ) {μ ν : ℝ} {D : ℕ} (hμ : 1 ≤ μ) (hν : 1 ≤ ν) (hD : ∀ k, (W.coeff k).totalDegree ≤ D)
    (w945463 : ∀ a ∈ w326994 W, w (z.val a) ≤ ν) (hwy : ∀ i, w (z.val (y i)) ≤ μ) :
    w (z.val ρ) ≤ ((∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 : ℕ) : ℝ) * (ν * μ ^ D) ∧
      (IsNonarchimedean w → w (z.val ρ) ≤ ν * μ ^ D) := by
  classical
  set n := W.natDegree
  have w107972 : ∀ (x : K) (hx : x ∈ z.A), z.val x = z.φ ⟨x, hx⟩ := fun x hx => by
    simp [w439130.V.v294081.val, hx]
  have w970366 : ∀ k d, ((W.coeff k).coeff d : K) ∈ z.A := by
    intro k d
    by_cases hd : d ∈ (W.coeff k).support
    · rcases lt_or_ge k n with hk | hk
      · exact hSA _ (w622865 hk hd)
      rcases hk.eq_or_lt with h | h
      · rw [← h, hW.coeff_natDegree, coeff_one]
        split_ifs
        exacts [z.A.one_mem, z.A.zero_mem]
      · rw [W.coeff_eq_zero_of_natDegree_lt h]
        simp [z.A.zero_mem]
    · rw [notMem_support_iff.mp hd]
      exact z.A.zero_mem
  have hB : 1 ≤ ν * μ ^ D := one_le_mul_of_one_le_of_one_le hν (one_le_pow₀ hμ)
  have w728137 : ∀ k, ∀ d ∈ (W.coeff k).support,
      w (∏ i ∈ d.support, z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ μ ^ D := by
    intro k d hd
    rw [map_prod w]
    calc ∏ i ∈ d.support, w (z.φ ((⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ∏ i ∈ d.support, μ ^ d i := by
          refine Finset.prod_le_prod₀ (fun i _ => w.nonneg _) fun i _ => ?_
          rw [map_pow, w.map_pow, ← w107972]
          exact pow_le_pow_left₀ (w.nonneg _) (hwy i) _
      _ = μ ^ (∑ i ∈ d.support, d i) := prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ D := pow_le_pow_right₀ hμ ((le_totalDegree hd).trans (hD k))
  have w220495 : ∀ k < n, ∀ d ∈ (W.coeff k).support,
      w (z.φ ((⟨_, w970366 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i)) ≤ ν * μ ^ D := by
    intro k hk d hd
    rw [map_mul, w.map_mul, map_prod, ← w107972]
    exact mul_le_mul (w945463 _ (w622865 hk hd)) (w728137 k d hd) (w.nonneg _) (by linarith)
  let b : ℕ → z.A := fun k => ∑ d ∈ (W.coeff k).support,
    (⟨_, w970366 k d⟩ : z.A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : z.A) ^ d i
  have hb : ∀ k, (b k : K) = aeval y (W.coeff k) := by
    intro k
    rw [aeval_def, eval₂_eq]
    push_cast [b]
    rfl
  have hbw : ∀ k < n, w (z.φ (b k)) ≤ (W.coeff k).support.card * (ν * μ ^ D) := by
    intro k hk
    rw [map_sum]
    refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => w220495 k hk d hd).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  have w576019 : ρ ^ n + ∑ k ∈ range n, aeval y (W.coeff k) * ρ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, hW.coeff_natDegree, map_one, one_mul,
      add_comm] at hρ
    exact hρ
  have w114503 : (⟨ρ, w574023⟩ : z.A) ^ n + ∑ k ∈ range n, b k * (⟨ρ, w574023⟩ : z.A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← w576019]
    simp only [hb]
  have w844770 : z.val ρ ^ n + ∑ k ∈ range n, z.φ (b k) * z.val ρ ^ k = 0 := by
    rw [w107972 ρ w574023]
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg z.φ w114503
  have hs : (0 : ℝ) ≤ ∑ k ∈ range n, ((W.coeff k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(w439130.V.w850248.w777179 w n _ _ w844770).trans (max_le ?_ ?_), fun hw =>
    w439130.V.w850248.w805587 w hw n _ _ hB (fun k hk => ?_) w844770⟩
  · push_cast
    nlinarith
  · push_cast
    rw [add_mul, one_mul, sum_mul]
    have := sum_le_sum fun k hk => hbw k (mem_range.mp hk)
    linarith
  · rw [map_sum]
    exact w439130.V.w850248.w795075 hw _ _ (by linarith)
      (w220495 k (mem_range.mp hk))

end Relation

end w114374

open w114374 in
theorem w524316 : w114374 := by
  classical
  intro G G' w513829 hT E g γ ι _ _ c y f hc hy hf hO F _ z hz w μ ν hμ hν hwy hwc
  have hG := w513829.1
  have w947525 : v074912.v602443 G := hT.1
  have hg1 : G g ≤ G' g := by simpa using w967015 w513829 g (n := 1) (by norm_num)
  have hg0 : g ≤ G' g := (w331226 hG g).le.trans hg1
  have hg2 : G (G g) ≤ G' g := by simpa using w967015 w513829 g (n := 2) (by norm_num)
  set A := Algebra.adjoin (gen c) (Set.range y) with hA
  have hmem : f ∈ (⨅ V : {V : ValuationSubring E.K // (A : Set E.K) ⊆ V.toSubring}, V.1.toSubring) := by
    refine Subring.mem_iInf.2 fun V => ?_
    refine hO V.1 (fun a ha => V.2 ?_) fun i => V.2 (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact A.algebraMap_mem (⟨a, ha⟩ : gen c)
  rw [iInf_valuationSubring_superset] at hmem
  have w005232 : IsIntegral (Subring.closure (A : Set E.K)) f := (mem_integralClosure_iff _ _).1 hmem
  have hint : IsIntegral A f := by
    have hle : Subring.closure (A : Set E.K) ≤ A.toSubring := Subring.closure_le.2 fun x hx => hx
    exact IsIntegral.map_of_comp_eq (Subring.inclusion hle) (RingHom.id E.K) (by ext; rfl) w005232
  obtain ⟨W, hW, w795580, hcoeff, w716797⟩ := w947525.2.2.2.2.2.2.2.2.2.2.1 E g γ ι c y f hc hy hf hint
  have w839725 : g ≤ G g := (w331226 hG g).le
  have w344235 : E.w889322 (G g) c := ⟨hc.1.trans w839725, hc.2.1.trans w839725, fun l => w968506 (hc.2.2 l) w839725⟩
  have w355553 : ∀ x, w854558 (G' g) E.y x → x ∈ z.A := fun x hx => (hz x hx).1
  have hSA : ∀ a ∈ w326994 W, a ∈ z.A := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := w158092 ha
    exact w355553 _ (w968506 ((hcoeff k).2 d) hg1)
  have w945463 : ∀ a ∈ w326994 W, w (z.val a) ≤ ν := by
    intro a ha
    obtain ⟨k, -, d, rfl⟩ := w158092 ha
    exact hwc _ (w326829 (w947525.2.2.2.2.1 E (G g) γ c _ w344235 ((hcoeff k).2 d) ((W.coeff k).coeff d).2) hg2)
      (w355553 _ (w968506 ((hcoeff k).2 d) hg1))
  have hyA : ∀ i, y i ∈ z.A := fun i => w355553 _ (w968506 (hy.2.2 i) hg0)
  have hfA : f ∈ z.A := w355553 _ (w968506 hf hg0)
  obtain ⟨h1, h2⟩ := w832736 hW w716797 z hSA hyA hfA w hμ hν (fun k => (hcoeff k).1) w945463 hwy
  have w144707 : ∑ k ∈ range W.natDegree, (W.coeff k).support.card + 1 ≤ G' g := by
    refine le_trans ?_ ((w705966 hG w795580 le_rfl hy.2.1).trans hg2)
    gcongr
    refine (sum_le_sum fun k _ => w894566 (hcoeff k).1).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  have w462571 : μ ^ G g ≤ μ ^ G' g := pow_le_pow_right₀ hμ hg1
  have w221587 : 0 ≤ ν := by linarith
  have hB : 0 ≤ ν * μ ^ G g := mul_nonneg w221587 (pow_nonneg (by linarith) _)
  refine ⟨h1.trans (le_trans (mul_le_mul (Nat.cast_le.2 w144707) (mul_le_mul_of_nonneg_left w462571 w221587) hB
    (Nat.cast_nonneg _)) (le_of_eq (by ring))), fun hw => (h2 hw).trans (mul_le_mul_of_nonneg_left w462571 w221587)⟩

end w387988.w430892
