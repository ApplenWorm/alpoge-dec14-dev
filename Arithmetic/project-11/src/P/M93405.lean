import P.M22050
import P.M03596

noncomputable section
namespace w403962.w820376.w057328
open w439130 w439130.V w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w357961.w080701 (w702044)

section w991617
variable {σ : Type}

private def w661807 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ := ∑ k ∈ q.support, w526300 (q.coeff k)

private theorem w069857 {q : Polynomial (MvPolynomial σ ℤ)} {t : Finset ℕ}
    (h : q.support ⊆ t) : w661807 q = ∑ k ∈ t, w526300 (q.coeff k) := by
  unfold w661807
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.1 hk, w802252]

private theorem w510550 (q : Polynomial (MvPolynomial σ ℤ)) (k : ℕ) :
    w526300 (q.coeff k) ≤ w661807 q := by
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => w526300 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk, w802252]
    exact Nat.zero_le _

private theorem w983077 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w661807 (p + q) ≤ w661807 p + w661807 q := by
  classical
  rw [w069857 (Polynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    w069857 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    w069857 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact w187810 _ _

private theorem w396325 {ι : Type} (t : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    w661807 (∑ i ∈ t, f i) ≤ ∑ i ∈ t, w661807 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w661807]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w983077 _ _).trans (Nat.add_le_add_left ih _)

private theorem w502933 (n : ℕ) (P : MvPolynomial σ ℤ) :
    w661807 (Polynomial.monomial n P) ≤ w526300 P := by
  classical
  rw [w069857 (Polynomial.support_monomial_subset n P), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem w366653 (p q : Polynomial (MvPolynomial σ ℤ)) :
    w661807 (p * q) ≤ w661807 p * w661807 q := by
  calc w661807 (p * q)
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, w526300 (p.coeff i) * w526300 (q.coeff j) := by
        rw [Polynomial.mul_eq_sum_sum]
        refine (w396325 _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [Polynomial.sum_def]
        refine (w396325 _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact (w502933 _ _).trans (w748342 _ _)
    _ = w661807 p * w661807 q := by unfold w661807; rw [Finset.sum_mul_sum]

private def v686540 (d t w : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ d ∧ (∀ k, (q.coeff k).totalDegree ≤ t) ∧ w661807 q ≤ 2 ^ w

private theorem v686540.mono {d t w d' t' w' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : v686540 d t
    w q)
    (hd : d ≤ d') (ht : t ≤ t') (hw : w ≤ w') : v686540 d' t' w' q :=
  ⟨h.1.trans hd, fun k => (h.2.1 k).trans ht, h.2.2.trans (Nat.pow_le_pow_right two_pos hw)⟩

private theorem v686540.mul {d t w d' t' w' : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)} (h : v686540 d t
    w p)
    (h' : v686540 d' t' w' q) : v686540 (d + d') (t + t') (w + w') (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h.1 h'.1), fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_mul]
    exact totalDegree_finsetSum_le fun x _ =>
      (totalDegree_mul _ _).trans (Nat.add_le_add (h.2.1 _) (h'.2.1 _))
  · rw [pow_add]
    exact (w366653 p q).trans (Nat.mul_le_mul h.2.2 h'.2.2)

private theorem w467643 {t w : ℕ} {P : MvPolynomial σ ℤ} (ht : P.totalDegree ≤ t) (hw : w526300 P ≤
    2 ^ w) :
    v686540 0 t w (Polynomial.C P) := by
  refine ⟨(Polynomial.natDegree_C P).le, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]
    split_ifs
    exacts [ht, by simp]
  · rw [← Polynomial.monomial_zero_left]
    exact (w502933 0 P).trans hw

private theorem v686540.pow {d t w : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : v686540 d t w q) (n :
    ℕ) :
    v686540 (n * d) (n * t) (n * w) (q ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, ← Polynomial.C_1]
    simpa using w467643 (σ := σ) (t := 0) (w := 0) (P := 1) (by simp) (by rw [w775602]; simp)
  | succ n ih =>
    rw [pow_succ]
    exact (ih.mul h).mono (Nat.succ_mul n d).ge (Nat.succ_mul n t).ge (Nat.succ_mul n w).ge

private theorem w879679 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : w596923 g
    q) :
    v686540 g g (2 * g) q := by
  refine ⟨h.1, fun k => (h.2 k).1, ?_⟩
  calc w661807 q = ∑ k ∈ Finset.range (g + 1), w526300 (q.coeff k) :=
        w069857 fun k hk => Finset.mem_range.2
          (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans h.1))
    _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (h.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem v686540.w278802 {d t w B : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : v686540 d t
    w q)
    (hd : d ≤ B) (ht : t ≤ B) (hw : w ≤ B) : w596923 B q :=
  ⟨h.1.trans hd, fun k => ⟨(h.2.1 k).trans ht,
    ((w510550 q k).trans h.2.2).trans (Nat.pow_le_pow_right two_pos hw)⟩⟩

private theorem w097468 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) :
    w526300 (rename f P) ≤ w526300 P := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (w856059 _ _).trans ?_
  change _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs
  exact Finset.sum_le_sum fun a _ => by rw [rename_monomial, w289370]

private theorem v686540.v900977 {τ : Type} (e : σ → τ) {d t w : ℕ} {q : Polynomial (MvPolynomial σ
    ℤ)}
    (h : v686540 d t w q) : v686540 d t w (q.map (rename e).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans h.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans (h.2.1 k)
  · refine le_trans ?_ h.2.2
    rw [w069857 (Polynomial.support_map_subset _ q)]
    exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_map]; exact w097468 _ _

private theorem w669383 (i : σ) : w526300 (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, w289370]
  rfl

end w991617

section Construction
variable {γ Φ η ψ ζ : Type} [Fintype η] {s : ℕ}

private def w178989 (η : Type) : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ η) := Sum.map id Sum.inl

private def w354809 (η : Type) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  q.map (rename (w178989 η)).toRingHom

private def w727117 (k : η → ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ := ∏ j, X (Sum.inr (Sum.inr j))
    ^ k j

private def w214840 (η : Type) [Fintype η] (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ :=
  rename (w178989 η) dl ^ (g + 2) * w727117 (fun _ => g * g + g + 1)

private def w136368 (𝓜 : w759676.w972680 γ s Φ Unit) (g : ℕ) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ)
    (k : η → ℤ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :=
  w354809 η (𝓜.el φ₁) ^ a₁ * w354809 η (𝓜.el φ₂) ^ a₂ *
    Polynomial.C (rename (w178989 η) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
      w727117 fun j => (k j + (g * g + g + 1 : ℕ)).toNat)

private def w345567 (𝓜 : w759676.w972680 γ s Φ Unit) (𝒞 : v995985 Φ η ψ ζ) (b D g : ℕ)
    :
    w413887 γ (Fin s ⊕ η) (ζ ⊕ Option Φ) (ψ × Φ) where
  D := w214840 η 𝓜.dl g
  W := w354809 η 𝓜.W
  z f := Sum.elim (fun i => (𝒞.z f.1 i).elim 0 fun μ => w136368 𝓜 g μ.1 1 μ.1 0 μ.2)
    fun o => o.elim (w136368 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) fun φ => w136368 𝓜 g φ 1 (𝓜.inv f.2) 1 0
  β f := w136368 𝓜 g (𝒞.β f.1).1 b f.2 D fun j => (b : ℤ) * (𝒞.β f.1).2 j
  monic := 𝓜.monic.1.map _

section Values
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ η → S)

omit [Fintype η] in
private theorem w608437 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w002467 c x (rename (w178989 η) P) = w002467 c (fun l => x (.inl l)) P := by
  have h : Sum.elim c x ∘ w178989 η = Sum.elim c fun l => x (.inl l) := by
    funext i
    rcases i with i | i <;> rfl
  simp only [w002467, coe_eval₂Hom, eval₂_rename, h]

omit [Fintype η] in
private theorem w416533 (Θ : S) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w678977 c x Θ (w354809 η q) = w678977 c (fun l => x (.inl l)) Θ q := by
  unfold w678977 w354809
  rw [Polynomial.eval₂_map, show (w002467 c x).comp (rename (w178989 η)).toRingHom =
    w002467 c (fun l => x (.inl l)) from RingHom.ext fun P => w608437 c x P]

private theorem w343222 (k : η → ℕ) : w002467 c x (w727117 k) = ∏ j, x (.inr j) ^ k
    j := by
  simp only [w727117, map_prod, map_pow, w002467, eval₂Hom_X', Sum.elim_inr]

private theorem w570006 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (g : ℕ) :
    w002467 c x (w214840 η dl g) =
      w002467 c (fun l => x (.inl l)) dl ^ (g + 2) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
  rw [w214840, map_mul, map_pow, w608437, w343222]

omit [Fintype η] in
private theorem w266687 (Θ : S) (p q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) :
    w678977 c x Θ (p * q) = w678977 c x Θ p * w678977 c x Θ q :=
        Polynomial.eval₂_mul _ _

omit [Fintype η] in
private theorem w410136 (Θ : S) (p : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ)) (n : ℕ) :
    w678977 c x Θ (p ^ n) = w678977 c x Θ p ^ n := Polynomial.eval₂_pow _ _ _

omit [Fintype η] in
private theorem w402711 (Θ : S) (P : MvPolynomial (γ ⊕ (Fin s ⊕ η)) ℤ) :
    w678977 c x Θ (Polynomial.C P) = w002467 c x P := Polynomial.eval₂_C _ _

variable (u : η → Sˣ) (hx : ∀ j, x (.inr j) = u j) (Θ : S) (v : Φ → S)
include hx

omit [Fintype η] in
private theorem w368884 {M : ℕ} (k : η → ℤ) (hk : ∀ j, 0 ≤ k j + M) (j : η) :
    ((u j ^ k j : Sˣ) : S) * x (.inr j) ^ M = x (.inr j) ^ (k j + M).toNat := by
  rw [hx, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (hk j)]

private theorem w163450 (𝓜 : w759676.w972680 γ s Φ Unit) (g : ℕ)
    (w573381 : ∀ f, w002467 c
             (fun l => x (.inl l)) 𝓜.dl * v f = w678977 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, 0 ≤ k j + (g * g + g + 1 : ℕ)) :
    w678977 c x Θ (w136368 𝓜 g φ₁ a₁ φ₂ a₂ k) =
      w002467 c x (w214840 η 𝓜.dl g) * (v φ₁ ^ a₁ * v φ₂ ^ a₂ * ((∏ j, u j ^ k j : Sˣ) :
          S)) := by
  have w728137 : ∏ j, x (.inr j) ^ (k j + (g * g + g + 1 : ℕ)).toNat =
      ((∏ j, u j ^ k j : Sˣ) : S) * ∏ j, x (.inr j) ^ (g * g + g + 1) := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (w368884 x u hx k hk j).symm
  have hK : w002467 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2) =
      w002467 c (fun l => x (.inl l)) 𝓜.dl ^ (g + 2 - a₁ - a₂) *
        w002467 c
            (fun l => x (.inl l)) 𝓜.dl ^ a₁ * w002467 c (fun l => x (.inl l)) 𝓜.dl ^ a₂ := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [w136368, w266687, w266687, w410136, w410136, w402711, w416533,
    w416533, map_mul, map_pow, w608437, w343222, w570006, ←
        w573381, ← w573381,
    w728137, hK]
  ring

variable [Fintype ψ] [Fintype ζ]

private theorem w488048 (𝓜 : w759676.w972680 γ s Φ Unit) (𝒞 : v995985 Φ η ψ ζ) {b D
    g : ℕ} (h𝒞 :
    𝒞.v074912 g)
    (w619306 : b + D ≤ g)
    (w573381 : ∀ f, w002467 c
             (fun l => x (.inl l)) 𝓜.dl * v f = w678977 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) :
    w678977 c x Θ ((w345567 𝓜 𝒞 b D g).β f) =
      w002467 c x (w214840 η 𝓜.dl g) * 𝒞.w734346 b D v u f := by
  have hk : ∀ j, 0 ≤ (b : ℤ) * (𝒞.β f.1).2 j + (g * g + g + 1 : ℕ) := by
    intro j
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  have w462571 : ((∏ j, u j ^ (𝒞.β f.1).2 j : Sˣ) ^ b) = ∏ j, u j ^ ((b : ℤ) * (𝒞.β f.1).2 j) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  change w678977 c x Θ (w136368 𝓜 g (𝒞.β f.1).1 b f.2 D
      fun j => (b : ℤ) * (𝒞.β f.1).2 j) = _
  rw [w163450 c x u hx Θ v 𝓜 g w573381 _ _ _ _ _ (by omega) hk]
  unfold v995985.w734346 v995985.w464261 w864373
  rw [mul_pow, ← Units.val_pow_eq_pow_val, w462571]
  ring

private theorem w668616 (𝓜 : w759676.w972680 γ s Φ Unit) (𝒞 : v995985 Φ η ψ ζ) {b D g :
    ℕ} (h𝒞 :
    𝒞.v074912 g)
    (w573381 : ∀ f, w002467 c
             (fun l => x (.inl l)) 𝓜.dl * v f = w678977 c (fun l => x (.inl l)) Θ (𝓜.el
             f))
    (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    w678977 c x Θ ((w345567 𝓜 𝒞 b D g).z f i) =
      w002467 c x (w214840 η 𝓜.dl g) * 𝒞.w553362 𝓜.inv v u f i := by
  have h0 : ∀ j, 0 ≤ (0 : η → ℤ) j + (g * g + g + 1 : ℕ) := fun j => by
    rw [Pi.zero_apply, zero_add]
    exact Int.natCast_nonneg _
  rcases i with i | o
  · change w678977 c x Θ ((𝒞.z f.1 i).elim 0
      fun μ => w136368 𝓜 g μ.1 1 μ.1 0 μ.2) = _ * 𝒞.v493246 v u
      f.1 i
    unfold v995985.v493246
    cases hz : 𝒞.z f.1 i with
    | none => simp [w678977]
    | some μ =>
      have hk : ∀ j, 0 ≤ μ.2 j + (g * g + g + 1 : ℕ) := by
        intro j
        have := (h𝒞.2 f.1 j).2 i μ hz
        have : g ≤ g * g + g + 1 := by omega
        omega
      simp only [Option.elim]
      rw [w163450 c x u hx Θ v 𝓜 g w573381 _ _ _ _ _ (by omega) hk, w864373]
      ring
  · cases o with
    | none =>
      change w678977 c x Θ (w136368 𝓜 g (𝓜.inv f.2) 1 (𝓜.inv f.2) 0 0) = _ * (1 * v (𝓜.inv
          f.2))
      rw [w163450 c x u hx Θ v 𝓜 g w573381 _ _ _ _ _ (by omega) h0]
      simp
    | some φ =>
      change w678977 c x Θ (w136368 𝓜 g φ 1 (𝓜.inv f.2) 1 0) = _ * (v φ * v (𝓜.inv f.2))
      rw [w163450 c x u hx Θ v 𝓜 g w573381 _ _ _ _ _ (by omega) h0]
      simp

end Values
end Construction

section Bounds
variable {γ Φ η ψ ζ : Type} [Fintype γ] [Fintype Φ] [Fintype η] {s : ℕ}

omit [Fintype γ] [Fintype Φ] in
private theorem w400549 (k : η → ℕ) :
    (w727117 (γ := γ) (s := s) k).totalDegree ≤ ∑ j, k j :=
  (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one]))

omit [Fintype γ] [Fintype Φ] in
private theorem w952685 (k : η → ℕ) : w526300 (w727117 (γ := γ) (s := s) k) ≤ 1 :=
  (w192587 _ _).trans ((Finset.prod_le_prod fun j _ =>
    (w473754 _ _).trans (by rw [w669383, one_pow])).trans (by rw [Finset.prod_const_one]))

private theorem w582404 (𝓜 : w759676.w972680 γ s Φ Unit) {g : ℕ} (w989108 :
    w003258.w069064 g 𝓜) (r : ℕ) (k : η → ℕ)
    :
    (rename (w178989 η) 𝓜.dl ^ r * w727117 k).totalDegree ≤ r * g + ∑ j, k j ∧
      w526300 (rename (w178989 η) 𝓜.dl ^ r * w727117 k) ≤ 2 ^ (r * g) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ ((totalDegree_rename_le _ _).trans w989108.2.1.1))) (w400549
        k)), ?_⟩
  calc _ ≤ w526300 (rename (w178989 η) 𝓜.dl ^ r) * w526300 (w727117 (γ := γ) (s := s) k) :=
      w748342 _ _
    _ ≤ (2 ^ g) ^ r * 1 := Nat.mul_le_mul ((w473754 _ _).trans
        (Nat.pow_le_pow_left ((w097468 _ _).trans w989108.2.1.2) r)) (w952685 k)
    _ = 2 ^ (r * g) := by rw [mul_one, ← pow_mul, mul_comm]

private theorem w439933 (𝓜 : w759676.w972680 γ s Φ Unit) {g : ℕ} (w989108 :
    w003258.w069064 g 𝓜) (φ₁ : Φ) (a₁ : ℕ)
    (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) :
    v686540 (a₁ * g + a₂ * g + 0)
      (a₁ * g + a₂ * g + ((g + 2 - a₁ - a₂) * g + ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat))
      (a₁ * (2 * g) + a₂ * (2 * g) + (g + 2 - a₁ - a₂) * g) (w136368 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have w298783 : ∀ f, v686540 g g (2 * g) (w354809 η (𝓜.el f)) := fun f =>
    (w879679 (w989108.2.2.2.1 f)).v900977 _
  have hC := w582404 𝓜 w989108 (g + 2 - a₁ - a₂) fun j => (k j + (g * g + g + 1 : ℕ)).toNat
  exact (((w298783 φ₁).pow a₁).mul ((w298783 φ₂).pow a₂)).mul (w467643 hC.1 hC.2)

private theorem w571344 (𝓜 : w759676.w972680 γ s Φ Unit) {g : ℕ} (w989108 :
    w003258.w069064 g 𝓜)
    (hη : Fintype.card η ≤ g) (φ₁ : Φ) (a₁ : ℕ) (φ₂ : Φ) (a₂ : ℕ) (k : η → ℤ) (ha : a₁ + a₂ ≤ g + 2)
    (hk : ∀ j, (k j).natAbs ≤ g * g + g + 1) :
    w596923 (8 * (g + 2) ^ 3) (w136368 𝓜 g φ₁ a₁ φ₂ a₂ k) := by
  have hsum : ∑ j, (k j + (g * g + g + 1 : ℕ)).toNat ≤ g * (2 * (g * g + g + 1)) :=
    calc _ ≤ ∑ _j : η, 2 * (g * g + g + 1) := Finset.sum_le_sum fun j _ => by have := hk j; omega
      _ = Fintype.card η * (2 * (g * g + g + 1)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hη
  have hA : a₁ * g + a₂ * g ≤ (g + 2) * g := by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha
  have hR : (g + 2 - a₁ - a₂) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have hA2 : a₁ * (2 * g) + a₂ * (2 * g) = 2 * (a₁ * g + a₂ * g) := by ring
  have hP : (g + 2) * g + (g + 2) * g + g * (2 * (g * g + g + 1)) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  have hP' : 3 * ((g + 2) * g) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  refine (w439933 𝓜 w989108 φ₁ a₁ φ₂ a₂ k).w278802 ?_ ?_ ?_ <;> omega

private theorem w076981 (𝓜 : w759676.w972680 γ s Φ Unit) {g : ℕ} (w989108 :
    w003258.w069064 g 𝓜)
    (hη : Fintype.card η ≤ g) : v992012 (8 * (g + 2) ^ 3) (w214840 η 𝓜.dl g) := by
  have h := w582404 (η := η) 𝓜 w989108 (g + 2) fun _ => g * g + g + 1
  have hsum : ∑ _j : η, (g * g + g + 1) ≤ g * (g * g + g + 1) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hη
  have hP : (g + 2) * g + g * (g * g + g + 1) ≤ 8 * (g + 2) ^ 3 := by
    nlinarith [Nat.zero_le (g * g), Nat.zero_le (g * g * g)]
  exact ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by nlinarith))⟩

end Bounds

private theorem w069882 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h :
    w596923 a q)
    (hab : a ≤ b) : w596923 b q :=
  ⟨h.1.trans hab, fun k => ⟨(h.2 k).1.trans hab, (h.2 k).2.trans (Nat.pow_le_pow_right two_pos
      hab)⟩⟩

private theorem w014367 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) : 8 * (g + 2) ^ 3 ≤ G' g
    := by
  obtain ⟨⟨hmono, w350180⟩, w453135⟩ := h
  have w547274 : ∀ y, y ≤ G y := fun y =>
    le_trans (by unfold w522146; exact le_trans (by omega) (Nat.le_self_pow (by positivity) (a + y +
        2)))
      (w350180 y)
  have w571671 : ∀ n y, y ≤ G^[n] y := by
    intro n y
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (w547274 _)
  have w376869 : 8 ≤ (g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by
      omega) 3)
  have w911673 : 6 ≤ (a + 10) ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by
      omega) 2)
  calc 8 * (g + 2) ^ 3 ≤ (g + 2) ^ 3 * (g + 2) ^ 3 := Nat.mul_le_mul_right _ w376869
    _ = (g + 2) ^ 6 := by ring
    _ ≤ (g + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) w911673
    _ ≤ w522146 a g := Nat.pow_le_pow_left (by omega) _
    _ ≤ G g := w350180 g
    _ ≤ G (G^[8] g) := hmono (w571671 8 g)
    _ = G^[9] g := (Function.iterate_succ_apply' G 8 g).symm
    _ ≤ G' g := w453135 g

theorem w400636 : w426908 w046860 := by
  intro a G G' w424931 γ Φ η ψ ζ _ _ _ _ _ s 𝓜 𝒞 b D g w989108 h𝒞 w619306
  have hN := w014367 w424931 g
  have hη : Fintype.card η ≤ g := by have := h𝒞.1; omega
  refine ⟨w345567 𝓜 𝒞 b D g, ⟨?_, ?_, fun f i => ?_, fun f => ?_⟩, ?_, ?_, ?_⟩
  · have h := w076981 𝓜 w989108 hη
    exact ⟨h.1.trans hN, h.2.trans (Nat.pow_le_pow_right two_pos hN)⟩
  · have hg : 2 * g ≤ G' g :=
      le_trans (by have := Nat.le_self_pow (n := 3) (by norm_num) (g + 2); omega) hN
    exact ((w879679 w989108.2.2.1).v900977 _).w278802 (by omega) (by omega) hg
  · refine w069882 ?_ hN
    rcases i with i | _ | φ
    · change w596923 _ ((𝒞.z f.1 i).elim 0 fun μ => w136368 𝓜 g μ.1 1 μ.1 0 μ.2)
      cases hz : 𝒞.z f.1 i with
      | none => exact ⟨by simp, fun k => ⟨by simp, by simp⟩⟩
      | some μ =>
        refine w571344 𝓜 w989108 hη _ _ _ _ _ (by omega) fun j => ?_
        have := (h𝒞.2 f.1 j).2 i μ hz
        omega
    · exact w571344 𝓜 w989108 hη _ _ _ _ _ (by omega) fun j => by simp
    · exact w571344 𝓜 w989108 hη _ _ _ _ _ (by omega) fun j => by simp
  · refine w069882 (w571344 𝓜 w989108 hη _ _ _ _ _ (by omega) fun j => ?_) hN
    have h1 := (h𝒞.2 f.1 j).1
    have h2 : ((b : ℤ) * (𝒞.β f.1).2 j).natAbs ≤ g * g := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (by omega) h1
    omega
  · intro I hI S _ c x Θ hc hD hW
    have hdl : w002467 c (fun l => x (.inl l)) 𝓜.dl ≠ 0 := by
      intro h0
      apply hD
      change w002467 c x (w214840 η 𝓜.dl g) = 0
      rw [w570006, h0, zero_pow (by omega), zero_mul]
    have hW' : w678977 c (fun l => x (.inl l)) Θ 𝓜.W = 0 := (w416533 c x Θ
        𝓜.W).symm.trans hW
    obtain ⟨h1, -⟩ := hI S c _ Θ (fun f => w678977 c (fun l => x (.inl l)) Θ (𝓜.el f) /
      w002467 c (fun l => x (.inl l)) 𝓜.dl) hc (isUnit_iff_ne_zero.2 hdl) hW' fun f =>
          mul_div_cancel₀ _ hdl
    change w678977 c x Θ (Polynomial.derivative (w354809 η 𝓜.W)) ≠ 0
    rw [w354809, Polynomial.derivative_map, ← w354809, w416533]
    exact h1.ne_zero
  · intro p _ n e c w887369
    obtain ⟨m, A, P, h, hh, w795580, w261986, hsum⟩ := w887369
    choose R hR w586463 using fun i => (w261986 i).2
    refine ⟨m, A, R, h, hh, w795580, fun i => ⟨(w261986 i).1, hR i⟩, ?_⟩
    intro S _ _ _ x Θ β Z c' hD hW w512847 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
    have w575570 : IsUnit (w002467 c' x (w214840 η 𝓜.dl g)) :=
        WittVector.isUnit_of_coeff_zero_ne_zero
        _ hD
    have w938349 := w575570
    rw [w570006] at w938349
    have hdl : IsUnit (w002467 c' (fun l => x (.inl l)) 𝓜.dl) :=
      isUnit_of_dvd_unit (dvd_mul_of_dvd_left (dvd_pow_self _ (show g + 2 ≠ 0 by omega)) _) w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => isUnit_of_dvd_unit (dvd_mul_of_dvd_right
      ((dvd_pow_self (x (.inr j)) (show g * g + g + 1 ≠ 0 by omega)).trans (Finset.dvd_prod_of_mem
          (fun j => x (.inr j) ^ (g * g + g + 1)) (Finset.mem_univ j))) _) w938349
    let u : η → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    let v : w300491 p Φ S :=
        fun f => ↑hdl.unit⁻¹ * w678977 c' (fun l => x (.inl l)) Θ (𝓜.el f)
    have w573381 : ∀ f, w002467 c' (fun l => x (.inl l)) 𝓜.dl * v f =
        w678977 c' (fun l => x (.inl l)) Θ (𝓜.el f) := fun f => by
      simp only [v]
      rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
    have w167635 : w281707 𝓜 p c (fun l => x (.inl l)) Θ v :=
      ⟨hdl, (w416533 c' x Θ 𝓜.W).symm.trans hW, w573381⟩
    refine ⟨fun i => ev (w702044 p) _ v (P i), fun i f => ?_, hsum S _ Θ v w167635⟩
    change ev (w702044 p) _ v (P i) = _
    rw [w586463 i f S _ Θ v u w167635]
    have w409617 : β f = 𝒞.w734346 b D v u f :=
      w575570.mul_left_cancel ((hβ f).trans (w488048 c' x u hx Θ v 𝓜 𝒞 h𝒞 w619306 w573381 f))
    have w222497 : ∀ i, Z f i = 𝒞.w553362 𝓜.inv v u f i := fun i => by
      have h1 : w002467 c' x (w214840 η 𝓜.dl g) * Z f i = w678977 c' x Θ
          ((w345567 𝓜 𝒞 b D
          g).z f i) :=
        w512847 f i
      rw [w668616 c' x u hx Θ v 𝓜 𝒞 h𝒞 w573381 f i] at h1
      exact w575570.mul_left_cancel h1
    have w179284 : Z f = 𝒞.w553362 𝓜.inv v u f := funext w222497
    rw [w409617, w179284]
  · intro F _ c t ϑ v u hP x
    have hdl : w002467 c t 𝓜.dl ≠ 0 := hP.1.ne_zero
    have hx : ∀ j, x (.inr j) = u j := fun j => rfl
    have w573381 : ∀ f, w002467 c (fun l => x (.inl l)) 𝓜.dl * v f =
        w678977 c (fun l => x (.inl l)) ϑ (𝓜.el f) := hP.2.2
    have hD0 : w002467 c x (w214840 η 𝓜.dl g) ≠ 0 := by
      rw [w570006]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (by rw [hx]; exact (u j).ne_zero))
    refine ⟨hD0, (w416533 c x ϑ 𝓜.W).trans hP.2.1, fun f i => ?_, fun f => ?_⟩
    · rw [w668616 c x u hx ϑ v 𝓜 𝒞 h𝒞 w573381 f i]
      exact mul_div_cancel_left₀ _ hD0
    · rw [w488048 c x u hx ϑ v 𝓜 𝒞 h𝒞 w619306 w573381 f]
      exact mul_div_cancel_left₀ _ hD0

end w403962.w820376.w057328
