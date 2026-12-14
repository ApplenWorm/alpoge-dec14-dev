module
public import P.M28601
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.w618655.w450958
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def w445088 (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def w821097 (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (w445088 e)).toRingHom (X (.inr (.inr true)))

private theorem w716486 {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (w821097 e q) = w930919 c (x ∘ e) ϑ q := by
  unfold w821097 w930919
  refine (Polynomial.hom_eval₂ q (rename (w445088 e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [w021680]
    · intro i
      cases i <;> simp [w021680, w445088]
  · simp

private theorem w857327 (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : w596923 b q) : v992012 (3 * b + 1) (w821097 e q) := by
  unfold w821097
  rw [Polynomial.eval₂_eq_sum_range]
  have h := w418337 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (w445088 e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact w586498 (by omega) (w248387 (w903527 (hq.2 i) (w445088 e))
        (w266155 (w721313 (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact w586498 (by have := hq.1; omega) h

end Eval

private theorem w069882 {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : w596923 b q) : w596923 b' q :=
  ⟨hq.1.trans h, fun k => w586498 h (hq.2 k)⟩

private theorem w008342 {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : w596923 b q) : w596923 (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact w248387 (hq.2 (k + 1)) (w191211 hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact w231464 _

private theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem w770380 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  have w376869 : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ w376869
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem w537285 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have w759487 : id ≤ G := fun x => w010388 hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le w759487 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section w156643
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem w376664 (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.v703907 c t ϑ ↔ w930919 c t ϑ 𝒮.W = 0 ∧ w930919 c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (w930919 c t ϑ (𝒮.A l) * w930919 c t ϑ 𝒮.B) ≠ 0 := by
  simp only [w156643.v703907, w156643.v724479, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def w590106 : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def w171983 (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename w590106 (Y j i)
  | .inr (.inl _) => w821097 e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (w821097 e (Polynomial.derivative 𝒮.W) * ∏ l, (w821097 e (𝒮.A l) * w821097 e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => w821097 e 𝒮.B * X (.inl l) - w821097 e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem w281654 (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (w171983 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ w930919 c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (w930919 c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (w930919 c (x ∘ e) ϑ (𝒮.A l) * w930919 c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, w930919 c (x ∘ e) ϑ 𝒮.B * x l = w930919 c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have w484628 : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ w590106 = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, w171983, aeval_rename, w484628, w716486, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem w341058 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.v703907 c t ϑ → (∀ i, aeval (𝒮.v724479 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.v724479 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, w930919 c t ϑ 𝒮.W = 0 → w930919 (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          w930919 (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        w930919 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.v225906 ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem w932329 {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : v992012 n F) :
    v992012 (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact w996726 h (w480969 (w191211 (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem w400858 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : w976274 a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.v074912 ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, v992012 ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : v992012 (G (G g)) (w171983 𝒮 e Y i) := by
  have hW := w857327 e hsize.2.1
  have hB := w857327 e hsize.2.2.1
  have hA := fun l => w857327 e (hsize.2.2.2.1 l)
  have w633919 := w010388 hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine w586498 ?_ (w903527 (hY j i) w590106)
    refine le_trans ?_ (hG.2 (G g))
    unfold w522146
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact w586498 ((w770380 hG g _ (by nlinarith)).trans w633919) hW
  · have w728137 := w524220 Finset.univ _ fun l _ => w248387 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at w728137
    have h := w932329 (w248387 (w721313 (.inr (.inr false)))
      (w248387 (w857327 e (w008342 hsize.2.1)) w728137))
    exact w586498 ((w770380 hG g _ (by nlinarith)).trans w633919) h
  · have h := w248387 hB (w721313 (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [w171983, sub_eq_add_neg]
    have h' := w996726 h (w480969 (w586498 (Nat.le_succ _) (hA (.inl l))))
    exact w586498 ((w770380 hG g _ (by nlinarith)).trans w633919) h'

end w156643

theorem w459533 : w387253 := by
  intro hRoot w821411 a G G' w878374 γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := w878374
  obtain ⟨J, _, D, P, w758293, hN⟩ := w821411 a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, v992012 ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          w930919 (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            w930919 (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (w069882 (w010388 hG g) hsize.2.1) (w758293 j).1 (w758293 j).2
  choose κ hκ Y w099323 hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, w171983 𝒮 e Y,
    fun i => w586498 ((w537285 hG g).trans (hG' g)) (w400858 𝒮 ρ hG hσ hsize e Y w099323 i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (w281654 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.v703907 c (x ∘ e) ϑ := (w376664 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(w341058 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : w930919 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, w156643.v724479]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (w376664 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (w281654 𝒮 e Y x c ϑ _).mpr
      ⟨(w341058 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : w930919 c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, w156643.v724479]
    field_simp

end w439130.v262029.w988133.v645707.w049159
