module
public import P.M66245
public import P.M37211
public import P.M81379
public import P.M26718

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial Module w439130.V.w972680
open w439130.w966260.Core (v827334)
open w439130.w966260.w930355 (w526300 w748342 w192587 w856059 w289370 w775602)
open Fintype (card)

namespace w128635

theorem w685476 {G : ℕ → ℕ} (hG : w767388 G) {a b : ℕ} (h : a ≤ 4 * b + 4) : a ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

theorem w472685 {G : ℕ → ℕ} (hG : w767388 G) {a c b : ℕ} (ha : a ≤ b) (hc : c ≤ b) : a * c ≤ G b := by
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith [Nat.mul_le_mul ha hc]

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [add_comm, Function.iterate_add_apply]
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (w685476 hG (by omega))

theorem w250630 {G : ℕ → ℕ} (hG : w767388 G) {a k b : ℕ} (h : a ≤ 4 * G^[k] b + 4) : a ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact w685476 hG h

theorem w907253 {G : ℕ → ℕ} (hG : w767388 G) {a c k b : ℕ} (ha : a ≤ G^[k] b) (hc : c ≤ G^[k] b) :
    a * c ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact w472685 hG ha hc

theorem w586498 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : a ≤ b) (hP : v992012 a P) : v992012 b P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {a b : ℕ} {x : K} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 h hb, he⟩

theorem w002415 {σ : Type} (k : ℕ) : v992012 k (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  show w526300 (1 : MvPolynomial σ ℤ) ≤ 2 ^ k
  rw [w775602]
  exact Nat.one_le_two_pow

theorem w231464 {σ : Type} (k : ℕ) : v992012 k (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem w248387 {σ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 a P) (hQ : v992012 b Q) :
    v992012 (a + b) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w748342 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

theorem w524220 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {k : ℕ} (hf : ∀ i ∈ s, v992012 k (f i)) :
    v992012 (s.card * k) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd s f).trans ?_, (w192587 s f).trans ?_⟩
  · simpa using Finset.sum_le_card_nsmul s _ k fun i hi => (hf i hi).1
  · refine (Finset.prod_le_pow_card s _ (2 ^ k) fun i hi => (hf i hi).2).trans (le_of_eq ?_)
    rw [← pow_mul, mul_comm]

theorem w312832 {σ : Type} (i : σ) (P : MvPolynomial σ ℤ) : w526300 (pderiv i P) ≤ P.totalDegree * w526300 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans ?_
  rw [show w526300 P = ∑ m ∈ P.support, (P.coeff m).natAbs from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, w289370, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((w439130.w966260.w930355.w673611 m i).trans (le_totalDegree hm))

theorem w954167 {σ : Type} {k : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 k P) (i : σ) :
    v992012 (2 * k) (pderiv i P) := by
  refine ⟨(w439130.w966260.v052606.w031176.w585398 i P).trans (hP.1.trans (by omega)), ?_⟩
  refine (w312832 i P).trans ?_
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) hP.2

theorem w097468 {σ τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) : w526300 (rename f P) ≤ w526300 P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [rename_monomial, w289370]


theorem w069882 {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hp : w596923 a p) :
    w596923 b p :=
  ⟨hp.1.trans h, fun k => w586498 h (hp.2 k)⟩

theorem w836320 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) {n : ℕ} (hn : a.natDegree < n) :
    w930919 c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k) := by
  rw [w930919, Polynomial.eval₂_eq_sum_range' _ hn, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, w276559]
  rfl

theorem w903165 {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) (n b : ℕ) (ha : ∀ k, v992012 b (a.coeff k)) :
    v992012 (b + 2 * n) (∑ k ∈ Finset.range n, rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_), (w856059 _ _).trans ?_⟩
  · refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans (ha k).1) ?_)
    rw [totalDegree_X_pow]
    have := Finset.mem_range.1 hk
    omega
  · calc ∑ k ∈ Finset.range n, w526300 (rename some (a.coeff k) * X none ^ k : MvPolynomial (Option σ) ℤ)
        ≤ ∑ _k ∈ Finset.range n, 2 ^ b := Finset.sum_le_sum fun k _ => (w748342 _ _).trans (by
          rw [X_pow_eq_monomial, w289370, Int.natAbs_one, mul_one]
          exact (w097468 _ _).trans (ha k).2)
      _ = n * 2 ^ b := by simp
      _ ≤ 2 ^ (b + 2 * n) := by
        rw [pow_add, mul_comm]
        exact Nat.mul_le_mul_left _ ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (by omega)))

theorem w456150 {σ : Type} {b : ℕ} {W : Polynomial (MvPolynomial σ ℤ)} (hW : w596923 b W)
    (k : ℕ) : v992012 (2 * b) ((Polynomial.derivative W).coeff k) := by
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact w231464 _
  have hk : k + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  have hQ : v992012 b ((k : MvPolynomial σ ℤ) + 1) := by
    rw [hC]
    refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
    show w526300 (C ((k + 1 : ℕ) : ℤ) : MvPolynomial σ ℤ) ≤ 2 ^ b
    rw [C_apply, w289370, Int.natAbs_natCast]
    exact hk.trans Nat.lt_two_pow_self.le
  rw [two_mul]
  exact w248387 (hW.2 (k + 1)) hQ

theorem w587752 {g g' : ℕ} {X : v386368} {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K}
    {c : γ → X.K} {w : ι → X.K} (h : g ≤ g') (hS : v686540 g X y c w) : v686540 g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => w968506 h (hS.size.1 j),
    fun l => w968506 h (hS.size.2.1 l), fun i => w968506 h (hS.size.2.2 i)⟩

variable {G : ℕ → ℕ}

theorem w297648 (w727006 : v074912.v602443 G) (E : w198150) {ι : Type} (w : ι → E.K) {k : ℕ}
    (hw : ∀ l, w854558 k E.y (w l)) {P : MvPolynomial ι ℤ} (hP : v992012 k P) : w854558 (G k) E.y (aeval w P) :=
  (w727006.2.1 E k ι).1 w _ hw ⟨P, 1, hP, w002415 k, by simp, by simp⟩

theorem w696858 (hG : w767388 G) (w727006 : v074912.v602443 G) (deriv : w617428 G) {g : ℕ} {X : v386368} {τ γ ι : Type}
    [Fintype τ] [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : v686540 g X y c w)
    (hs : 0 < X.s) (u : Fin X.s → X.K) (hu : ∀ i, w854558 g y (u i)) :
    w854558 (G^[4] g) y (w693344 X.D u) := by
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have hg : g ≤ G g := w685476 hG (by omega)
  have w404670 : w854558 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have hconst : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → w854558 (G g) y (m : X.K) := fun m hm =>
    (w727006.1 E g _ _ w404670 w404670).2.2.2.2.2 m hm
  have h0 : w854558 (G g) y (0 : X.K) := by simpa using hconst 0 (by simp)
  have h1 : w854558 (G g) y (1 : X.K) := by simpa using hconst 1 (by simpa using Nat.one_le_two_pow)
  have hD : ∀ a x, w854558 (G g) y x → w854558 (G (G g)) y (X.D a x) := fun a x hx =>
    deriv (G g) X τ γ ι y c w (X.D a) (w587752 hg hS)
      (fun j => by
        rw [X.vertical a (c j) (by rw [hS.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
        exact h0)
      (fun i => by
        rw [X.dual a i]
        split_ifs
        · exact h1
        · exact h0) x hx
  have hgg : G g ≤ G (G g) := w685476 hG (by omega)
  have hentry : ∀ a i, w854558 (G (G (G g))) y (X.D a (u i) / u i) := fun a i => by
    rw [div_eq_mul_inv]
    exact (w727006.1 E _ _ _ (hD a _ (w968506 hg (hu i)))
      (w968506 hgg (w727006.1 E _ _ _ (hu i) (hu i)).2.2.2.1)).2.1
  have hcard : Fintype.card (Fin X.s) ≤ G (G (G g)) := by
    have := hS.card_le
    have h3 : G (G g) ≤ G (G (G g)) := w685476 hG (by omega)
    simp only [Fintype.card_fin]
    omega
  exact (w727006.2.1 E _ (Fin X.s)).2 _ hcard fun a i => hentry a i

end w128635

open w128635 in
theorem w293407 : w128635 := by
  intro free cover identities tree G G' hL w727006 deriv generator exchange g X τ γ ι _ _ _ y c w hS hs B _ ξ hB w981180 hξ
  classical
  have hG := hL.1
  let E : w198150 := { K := X.K, τ := τ, y := y, indep := hS.indep }
  have lv : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => w496146 hG h g
  have up : ∀ {i j : ℕ} {x : X.K}, i ≤ j → w854558 (G^[i] g) y x → w854558 (G^[j] g) y x :=
    fun h hx => w968506 (lv _ _ h) hx
  have w718892 : ∀ {j : ℕ} {x : X.K}, w854558 g y x → w854558 (G^[j] g) y x :=
    fun hx => w968506 (lv 0 _ (Nat.zero_le _)) hx
  have hsg : X.s ≤ g := by have := hS.card_le; omega
  have w167722 : card γ ≤ g := by have := hS.card_le; omega
  obtain ⟨B', _, η, root, par, rk, pos, hcard, w023342, w432456, hT, hη, hrk, w424931, w546134⟩ := tree X hs B ξ hξ
  have w887682 : ∀ β i, w854558 g y (η β i) := fun β i => by
    rcases w023342 β i with h | ⟨β', i', h⟩
    · rw [h]
      exact hS.size.2.2 i
    · rw [h]
      exact w981180 β' i'
  have w404670 : w854558 g y (X.T ⟨0, hs⟩) := hS.size.2.2 _
  have w313712 : w854558 (G^[1] g) y (1 : X.K) := by
    simpa using (w727006.1 E g _ _ w404670 w404670).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨ϑ, W, w140698, w703229, w939007, hW, hW', w159613, hgen⟩ := generator g X τ γ ι y c w hS
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), v992012 (G g) P ∧ n ≠ 0 ∧ m ≠ 0 ∧
      w854558 (G^[3] g) y n ∧ w854558 (G^[3] g) y m ∧ (β ≠ root →
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr none) P) = n ∧
      w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) (pderiv (.inr (some (pos β))) P) = m ∧
      w693344 X.D (η (par β)) * η (par β) (pos β) * n = -(w693344 X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, w231464 _, one_ne_zero, one_ne_zero, up (by norm_num) w313712, up (by norm_num) w313712,
        fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hS (η β) (η (par β)) (pos β)
        (fun i => ⟨w887682 β i, w887682 (par β) i⟩) (hη β).1 (hη (par β)).1 (w424931 β h).2
      have w107972 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, v992012 (G^[2] g) Q → w854558 (G^[3] g) y
          (w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) Q) := fun Q hQ => by
        rw [w276559]
        refine w297648 w727006 E _ (fun l => ?_) hQ
        rcases l with j | (_ | i)
        · exact w718892 (j := 2) (hS.size.1 j)
        · exact w718892 (j := 2) (w887682 _ _)
        · exact w718892 (j := 2) (w887682 _ _)
      have hd : ∀ i, v992012 (G^[2] g) (pderiv i P) := fun i =>
        w586498 (w250630 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega))
          (w954167 hPb i)
      exact ⟨P, _, _, hPb, h1, h2, w107972 _ (hd _), w107972 _ (hd _), fun _ => ⟨h0, rfl, rfl, h3⟩⟩
  choose P du w069959 hPb w496664 w561340 w754564 w836268 hP using hex
  have hlj : ∀ β, w854558 (G^[4] g) y (w693344 X.D (η β)) := fun β =>
    w696858 hG w727006 deriv hS hs (η β) (w887682 β)
  have w717500 : w854558 (G^[2] g) y ϑ := up (i := 1) (by norm_num) w140698
  obtain ⟨a₀, w519931, ha₀, ha₀', hsub, w555764, w522617⟩ : ∃ a₀ w519931 : X.K, a₀ ≠ 0 ∧ w519931 ≠ 0 ∧ a₀ - w519931 = ϑ ∧
      w854558 (G^[3] g) y a₀ ∧ w854558 (G^[3] g) y w519931 := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], up (by norm_num) w313712, up (by norm_num) w313712⟩
    · refine ⟨ϑ + ϑ, ϑ, by rw [← two_mul]; exact mul_ne_zero two_ne_zero h, h, by ring,
        (w727006.1 E _ _ _ w717500 w717500).1, up (by norm_num) w717500⟩
  have w109433 : w854558 (G^[3] g) y (w930919 c X.T ϑ (Polynomial.derivative W)) := by
    have hn : (Polynomial.derivative W).natDegree < W.natDegree + 1 :=
      (Polynomial.natDegree_derivative_le W).trans_lt (by omega)
    rw [w836320 c X.T ϑ _ hn]
    refine w297648 w727006 E _ (fun o => ?_)
      (w586498 ?_ (w903165 _ _ _ (w456150 w703229)))
    · rcases o with _ | j | i
      · exact w717500
      · exact w718892 (j := 2) (hS.size.1 j)
      · exact w718892 (j := 2) (hS.size.2.2 i)
    · have := w703229.1
      exact w250630 hG (k := 1) (b := g) (by simp only [Function.iterate_one]; omega)
  let w056248 : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => w693344 X.D (η β)) ∪ Finset.univ.image du ∪ Finset.univ.image w069959 ∪
      {w930919 c X.T ϑ (Polynomial.derivative W), a₀, w519931}
  have w845739 : ∀ x ∈ w056248, x ≠ 0 ∧ w854558 (G^[4] g) y x := by
    intro x hx
    simp only [w056248, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    · exact ⟨(hη p.1).2.1 p.2, w718892 (w887682 _ _)⟩
    · exact ⟨(hη β).1, hlj β⟩
    · exact ⟨w496664 β, up (by norm_num) (w754564 β)⟩
    · exact ⟨w561340 β, up (by norm_num) (w836268 β)⟩
    · exact ⟨hW', up (by norm_num) w109433⟩
    · exact ⟨ha₀, up (by norm_num) w555764⟩
    · exact ⟨ha₀', up (by norm_num) w522617⟩
  let F₀ : Finset X.K := w056248 ∪ w056248.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ x⁻¹ ∈ F₀ ∧ w854558 (G^[5] g) y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(w845739 x h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), up (by norm_num) (w845739 x h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (w845739 z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz, ?_⟩
      exact (w727006.1 E _ _ _ (w845739 z hz).2 (w845739 z hz).2).2.2.2.1
  have w045588 : ∀ x ∈ w056248, x ∈ F₀ := fun x h => Finset.mem_union_left _ h
  have w533116 : ∀ β i, η β i ∈ F₀ := fun β i => w045588 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))))
  have w807409 : ∀ β, (w693344 X.D (η β))⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))).2.1
  have w222514 : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))).2.1
  have w381798 : ∀ β, (w069959 β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (w045588 _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))).2.1
  have w044787 : (w930919 c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (w045588 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))).2.1
  have w714634 : a₀ ∈ F₀ :=
    w045588 _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have w251055 : w519931 ∈ F₀ := w045588 _ (Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have w344089 : card B' ≤ G^[3] g := by
    have h1 : X.s + 1 ≤ G^[1] g := w250630 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h2 : card B ≤ G^[1] g := w250630 hG (k := 0) (b := g) (by simp only [Function.iterate_zero_apply]; omega)
    have h3 : (X.s + 1) * card B ≤ G^[2] g := w907253 hG h1 h2
    exact hcard.trans (w250630 hG (k := 2) (b := g) (by omega))
  have w186655 : w056248.card ≤ G^[5] g := by
    have w874173 : X.s ≤ G^[3] g := hsg.trans (lv 0 3 (by norm_num))
    have h4 : card B' * X.s ≤ G^[4] g := w907253 hG w344089 w874173
    have w341115 := lv 3 4 (by norm_num)
    have hc : w056248.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_three))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_image_le.trans (by simp)))
      exact Finset.card_image_le.trans (by simp)
    exact hc.trans (w250630 hG (k := 4) (b := g) (by omega))
  have w291209 : F₀.card ≤ G^[6] g := by
    have : F₀.card ≤ w056248.card + w056248.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    exact this.trans (w250630 hG (k := 5) (b := g) (by omega))
  have hrep : ∀ f : {x // x ∈ F₀}, ∃ (q : MvPolynomial (γ ⊕ Fin X.s) ℤ)
      (a : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), v992012 (G^[6] g) q ∧ w596923 (G^[6] g) a ∧
        w021680 c X.T q ≠ 0 ∧ w021680 c X.T q * f.1 = w930919 c X.T ϑ a :=
    fun f => hgen (G^[5] g) (lv 0 5 (by norm_num)) f.1 (hF₀ f.1 f.2).2.2
  choose q num hqb w121014 hq hnum using hrep
  have w730356 : ∀ p r, w930919 c X.T ϑ (p * Polynomial.C r) = w930919 c X.T ϑ p * w021680 c X.T r := fun p r => by
    simp only [w930919, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have w729139 : F₀.card * G^[6] g ≤ G^[7] g := w907253 hG w291209 le_rfl
  obtain ⟨dl, w516297, w487927, w065205⟩ : ∃ dl : MvPolynomial (γ ⊕ Fin X.s) ℤ, v992012 (G^[7] g) dl ∧
      w021680 c X.T dl ≠ 0 ∧ ∀ f : {x // x ∈ F₀}, ∃ p, w596923 (G^[8] g) p ∧
        w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    refine ⟨∏ f' : {x // x ∈ F₀}, q f', ?_, ?_,
      fun f => ⟨num f * Polynomial.C (∏ f' ∈ Finset.univ.erase f, q f'), ?_, ?_⟩⟩
    · refine w586498 ?_ (w524220 Finset.univ q fun i _ => hqb i)
      simpa using w729139
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun f' _ => hq f'
    · have he : (Finset.univ.erase f).card * G^[6] g ≤ G^[7] g :=
        (Nat.mul_le_mul_right _ (Finset.card_erase_le.trans (by simp))).trans w729139
      have w710631 := lv 6 7 (by norm_num)
      have w376869 : G^[6] g + (Finset.univ.erase f).card * G^[6] g ≤ G^[8] g :=
        w250630 hG (k := 7) (b := g) (by omega)
      refine ⟨(Polynomial.natDegree_mul_C_le _ _).trans ((w121014 f).1.trans (w710631.trans (lv 7 8 (by norm_num)))),
        fun k => ?_⟩
      rw [Polynomial.coeff_mul_C]
      exact w586498 w376869 (w248387 ((w121014 f).2 k) (w524220 _ _ fun i _ => hqb i))
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), w730356, ← hnum, map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h => (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  obtain ⟨F, w584841, w250628, w103686, hF0, w515877, hFc⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (w021680 c X.T dl)⁻¹ ∈ F ∧ (∀ x ∈ F, x ∈ F₀ ∨ x = w021680 c X.T dl ∨ x = (w021680 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {w021680 c X.T dl, (w021680 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases, ?_, ?_,
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact (hF₀ x h).1
      · exact w487927
      · exact inv_ne_zero w487927
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.1
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have w804777 := lv 7 8 (by norm_num)
  have w298783 : ∀ f : {x // x ∈ F}, ∃ p, w596923 (G^[8] g) p ∧ w021680 c X.T dl * f.1 = w930919 c X.T ϑ p := by
    intro f
    rcases w103686 f.1 f.2 with h | h | h
    · exact w065205 ⟨f.1, h⟩
    · refine ⟨Polynomial.C (dl * dl), ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_C]
        split_ifs
        · exact w586498 (w250630 hG (k := 7) (b := g) (by omega)) (w248387 w516297 w516297)
        · exact w231464 _
      · rw [h]
        show _ = Polynomial.eval₂ (w021680 c X.T) ϑ (Polynomial.C (dl * dl))
        rw [Polynomial.eval₂_C, map_mul]
    · refine ⟨1, ⟨by simp, fun k => ?_⟩, ?_⟩
      · rw [Polynomial.coeff_one]
        split_ifs
        · exact w002415 _
        · exact w231464 _
      · rw [h, mul_inv_cancel₀ w487927]
        simp only [w930919, Polynomial.eval₂_one]
  choose el w478883 w298783 using w298783
  have w406747 : w854558 (G^[8] g) y (w021680 c X.T dl) := by
    rw [w276559]
    refine w297648 w727006 E _ (fun l => ?_) w516297
    rcases l with j | i
    · exact w718892 (j := 7) (hS.size.1 j)
    · exact w718892 (j := 7) (hS.size.2.2 i)
  have w649909 : w854558 (G^[9] g) y (w021680 c X.T dl)⁻¹ := (w727006.1 E _ _ _ w406747 w406747).2.2.2.1
  have w619423 : G^[9] g ≤ G' g := (lv 9 99 (by norm_num)).trans (hL.2 g)
  have hFs : ∀ x ∈ F, w854558 (G' g) y x := by
    intro x hx
    refine w968506 w619423 ?_
    rcases w103686 x hx with h | rfl | rfl
    · exact up (by norm_num) (hF₀ x h).2.2
    · exact up (by norm_num) w406747
    · exact w649909
  let 𝓜 : v827334 γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, w515877 f.1 f.2⟩
      fr := fun β i => ⟨η β i, w584841 _ (w533116 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, w584841 _ (w222514 β)⟩
      u' := fun β => ⟨(w069959 β)⁻¹, w584841 _ (w381798 β)⟩
      w353116 := fun β => ⟨(w693344 X.D (η β))⁻¹, w584841 _ (w807409 β)⟩
      monic := ⟨w939007, fun _ => Polynomial.monic_X⟩
      w768924 := fun β => (hη β).2.2
      w947049 := hrk
      step := fun β h => ⟨(w424931 β h).1, fun i hi => Subtype.ext ((w424931 β h).2 i hi)⟩ }
  have hmb : w674945 (G' g) 𝓜 := by
    have w643135 := lv 1 8 (by norm_num)
    have w002413 := lv 8 9 (by norm_num)
    refine ⟨?_, w586498 (w804777.trans (w002413.trans w619423)) w516297,
      w069882 ((show G g ≤ G^[8] g from w643135).trans (w002413.trans w619423)) w703229,
      fun f => w069882 (w002413.trans w619423) (w478883 f),
      fun β => w586498 ((show G g ≤ G^[8] g from w643135).trans (w002413.trans w619423)) (hPb β)⟩
    have hΦ : Fintype.card {x // x ∈ F} = F.card := Fintype.card_coe F
    have w717463 := lv 0 6 (by norm_num)
    have w859713 := lv 3 6 (by norm_num)
    have h7 : X.s + card γ + F.card + card B' ≤ G^[7] g := w250630 hG (k := 6) (b := g) (by
      simp only [Function.iterate_zero_apply] at w717463
      omega)
    show X.s + card γ + Fintype.card {x // x ∈ F} + card B' ≤ G' g
    rw [hΦ]
    exact h7.trans ((lv 7 9 (by norm_num)).trans w619423)
  let e : {x // x ∈ F} := ⟨_, w584841 _ w044787⟩
  have w759487 : v359278 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2), fun i => congrFun w432456 i, ?_, ?_⟩
    · show (w693344 X.D (η root))⁻¹ = ∏ i, X.T i
      rw [w432456]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, w015394 (hη β).1 (hη (par β)).1 (w496664 β) (w561340 β) h3⟩
      · show (du β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (w496664 β)
      · show (w069959 β)⁻¹ * w021680 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (w561340 β)
  have w275217 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hS.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S) (v' : {x // x ∈ F} → S),
      w094771 (v064536 c) c' → IsUnit (w021680 c' T' 𝓜.dl) → w930919 c' T' Θ 𝓜.W = 0 →
      (∀ f, w021680 c' T' 𝓜.dl * v' f = w930919 c' T' Θ (𝓜.el f)) →
      w094771 (v064536 (w159130 c X.T ϑ Subtype.val)) (w159130 c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c X.T ϑ Subtype.val c'
      T' Θ v' w939007 w159613 hW w298783 (free X.K X.κ γ (Fin X.s) c X.T w275217 X.basis.1 S c' T' hc') hunit hΘ hv'
  let w537118 : {x // x ∈ F} := ⟨a₀, w584841 _ w714634⟩
  let sa' : {x // x ∈ F} := ⟨w519931, w584841 _ w251055⟩
  let w582664 : {x // x ∈ F} := ⟨(w021680 c X.T dl)⁻¹, w250628⟩
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val, hmb,
    w968506 ((lv 1 9 (by norm_num)).trans w619423) w140698, fun f => hFs f.1 f.2, ?_, ?_, w487927, hW, w298783, ?_, ?_⟩
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS' := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') w759487
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS'.1, hS'.1⟩, rfl⟩, hS'.2⟩
  · refine ⟨w537118, sa', w582664, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have w577065 := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := w577065 (MvPolynomial.X (Sum.inr (some w537118)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [v064536, RingHom.mem_ker, map_sub, aeval_X, w159130, Sum.elim_inr, Option.elim_some,
          Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := w577065 (MvPolynomial.X (Sum.inr (some w582664)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [v064536, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130,
        Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← w276559]
      exact sub_eq_zero.2 (inv_mul_cancel₀ w487927))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, w159130, Sum.elim_inr, Sum.elim_comp_inl,
      Option.elim_some, Option.elim_none, ← w276559] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' w577065 w759487).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := w546134 β
    exact ⟨β', π, h⟩

end w439130.V.w618655.Field
