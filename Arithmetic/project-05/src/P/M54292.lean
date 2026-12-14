module
public import P.M50906

@[expose] public section

noncomputable section
namespace w439130.v875870.w474686
open w351061 MvPolynomial NumberField w439130.V w439130.V.w618655 w439130.V.w214750

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem w804391 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

private theorem w527509 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem w122683 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (hs : (s.sum fun _ e => e) ≤ g) :
    v992012 g (monomial s (1 : ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_monomial s one_ne_zero]; exact hs, ?_⟩
  simp only [support_monomial, one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

private theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  unfold v294081.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem w616715 {F : Type} [Field F] [NumberField F] (hl : w110534) (w : w877358 F) {N N' : ℕ+}
    (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

theorem w318439 {G : ℕ → ℕ} (hl : w110534) (hG : w767388 G) (hS : v074912.v602443 G) (hT : w819699 G)
    {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {q s m : ℕ} {t : Fin q → Fin s → P.K} {a : Fin q → P.K}
    {σ : Fin (P.n + 1) → P.K} (hP : w260337 g P T) (hs : s ≤ g) (hm : m ≤ g)
    (ht : ∀ i j, w854558 g (P.x ∘ T) (t i j)) (ha : ∀ i, w854558 g (P.x ∘ T) (a i))
    (hσ : ∀ l, w854558 g (P.x ∘ T) (σ l))
    (w114966 : ∀ i (O : ValuationSubring P.K), w032380 O (t i) → ∀ l, σ l * a i ^ m ∈ O)
    {F : Type} [Field F] [NumberField F] (z : v294081 P.K F) (hz : w845992 (G (G (g + 1))) (P.x ∘ T) z)
    (w : w877358 F) (i : Fin q) (hw : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (v038148 g)) (l : Fin (P.n + 1)) :
    w.norm (z.val (σ l * a i ^ m)) ≤ w.bound (v038148 (G (G (g + 1)))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  set e := G (g + 1) with he
  have w112245 : g + 1 < e := hG.v269580 (g + 1)
  have heG : e < G e := hG.v269580 e
  by_cases hb : σ l * a i ^ m = 0
  · rw [hb, v767216, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hτ : Fintype.card E.τ ≤ e := by
    change Fintype.card (Fin P.n) ≤ e
    rw [Fintype.card_fin]
    have := w804391 hP
    omega
  let v : Fin 2 → P.K := ![σ l, a i]
  have w573381 : ∀ k, w854558 (g + 1) E.y (v k) := by
    intro k
    fin_cases k
    · exact w968506 (hσ l) (Nat.le_succ g)
    · exact w968506 (ha i) (Nat.le_succ g)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) ≤ g + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hden : aeval v (monomial d (1 : ℤ)) = σ l * a i ^ m := by
    simp [d, v, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have w313712 : v992012 (g + 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    rw [← C_1, C_apply]
    exact w122683 0 (by simp)
  have w775088 := (hS.2.1 E (g + 1) (Fin 2)).1 v
  have w292343 : w854558 e E.y (σ l * a i ^ m) :=
    w775088 _ w573381 ⟨monomial d 1, 1, w122683 d hd, w313712, by rw [map_one]; exact one_ne_zero,
      by rw [map_one, one_mul, hden]⟩
  have w804725 : w854558 e E.y (σ l * a i ^ m)⁻¹ :=
    w775088 _ w573381 ⟨1, monomial d 1, w313712, w122683 d hd, by rw [hden]; exact hb,
      by rw [hden, mul_inv_cancel₀ hb, map_one]⟩
  have hFa : E.w889322 e (t i) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun j => w968506 (ht i j) (by omega)⟩
  have w172889 : E.w889322 e (fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun _ => w804725⟩
  have w107972 : ∀ O : ValuationSubring E.K, w032380 O (t i) →
      ∃ j : Fin 1, 1 ≤ O.valuation ((fun _ : Fin 1 => (σ l * a i ^ m)⁻¹) j) := fun O hO =>
    ⟨0, w527509 O (inv_ne_zero hb) (by rw [inv_inv]; exact w114966 i O hO l)⟩
  have w162088 : ∀ j, w.norm (z.val (t i j)) ≤ w.bound (v038148 e) := fun j =>
    (hw j).trans (w616715 hl w (PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (by omega))))
  obtain ⟨-, hT'⟩ := hT E e (Fin s) (Fin 1) (t i) _ hFa w172889 w107972 F z w hz w162088
  have hmem : σ l * a i ^ m ∈ z.A := w544671 z hz heG.le w292343
  have w455385 : (σ l * a i ^ m)⁻¹ ∈ z.A := w544671 z hz heG.le w804725
  obtain ⟨hinv, w713276⟩ := v122144 z hmem w455385 hb
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (z.val (σ l * a i ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => w713276 (((hN w _ 0).2.2.2.1).1 h.symm)
  rwa [← div_eq_mul_inv, one_le_div hpos] at hT'

end w439130.v875870.w474686
