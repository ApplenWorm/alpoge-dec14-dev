import P.M30599

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open Cone w541206

private theorem w778249 (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem w266739 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w767945 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem w877535 {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem w938894 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (w778249 _).le

private theorem w611142 (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (w778249 _))

private theorem w591974 {G : ℕ → ℕ} (hG : w767388 G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (w266739 ih).trans (hG.2 _)

private theorem w376659 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (w778249 _).le.trans (hG.2 _)

private theorem w844199 : Monotone w531275 := fun a b h => by
  unfold w531275
  calc ex^[ex^[9] a] a ≤ ex^[ex^[9] a] b := w266739.iterate _ h
    _ ≤ ex^[ex^[9] b] b := w938894 b (w266739.iterate 9 h)

private theorem w389996 {G G' : ℕ → ℕ} (h : v383889 1 G G') (g n : ℕ) : ex (w090209 g n) ≤ G' (g + n) := by
  set b := g + n
  have w754179 : ex^[9] b + 4 ≤ ex^[10] b := by
    rw [show ex^[10] b = ex (ex^[9] b) from Function.iterate_succ_apply' ex 9 b]
    have := w767945 (ex^[9] b)
    nlinarith
  have hT : ex^[9] b + 4 ≤ G^[99] b :=
    w754179.trans ((w938894 b (by norm_num : 10 ≤ 99)).trans (w591974 h.1 99 b))
  calc ex (w090209 g n) = ex^[4 + ex^[9] b] b := by
        rw [Function.iterate_add_apply]; rfl
    _ = ex^[ex^[9] b + 4] b := by rw [Nat.add_comm]
    _ ≤ G^[ex^[9] b + 4] b := w591974 h.1 _ _
    _ ≤ G^[G^[99] b] b := w376659 h.1 b hT
    _ ≤ G' b := h.2 b

private theorem w140324 (g r : ℕ) (S₀ : Finset ℕ) (w209012 : w147810 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (w541206.w740608 g).card + (2 * g + 3) + r + w531275 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
      ex (w531275 g) := by
  have w462571 : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := w767945 g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (w778249 _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (w778249 _).le
  have w341115 : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (w778249 _).le
  have h4 : ex (ex (ex (ex g))) ≤ w531275 g :=
    w938894 g ((by norm_num : 4 ≤ 9).trans (w611142 g 9))
  have hcard : (w541206.w740608 g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [w541206.w740608, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (w541206.w740608 g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := w877535 (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have w694113 : ex (2 * g) ≤ ex (ex g) := w266739 (by omega)
    have w033666 : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (w877535 (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := w462571 _
      _ ≤ ex (ex (ex g)) := w266739 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (w209012.2 i hi).2.le
    rw [w209012.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := w767945 (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := w767945 _
  have w911673 : 6 * w531275 g ≤ ex (w531275 g) := by have := w767945 (w531275 g); nlinarith
  omega

private theorem w056868 (g n : ℕ) :
    (w740608 g n).card = (w541206.w740608 g).card + n * (4 * g + 1) := by
  simp [w740608, Finset.card_disjSum, Finset.card_product]

private theorem v022012 {G G' : ℕ → ℕ} (h : v383889 1 G G') (g n r : ℕ) (S₀ : Finset ℕ) (hg : 0 < g)
    (w209012 : w147810 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (w740608 g n).card + (2 * g + 3) + r + w090209 g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' (g + n) := by
  rw [w056868]
  have h₁ := w140324 g r S₀ w209012 hr
  have h₂ : ex (w531275 g) ≤ ex (w531275 (g + n)) := w266739 (w844199 (by omega))
  have h₃ : 2 * (n * (4 * g + 1)) ≤ ex (w531275 (g + n)) := by
    obtain ⟨b, w265184⟩ : ∃ b, b = g + n := ⟨_, rfl⟩
    rw [← w265184]
    have hb : (b + 2) ^ 3 ≤ ex b := Nat.pow_le_pow_right (by omega) (by omega)
    have hb' : ex b ≤ w531275 b := w938894 b ((by norm_num : 1 ≤ 9).trans (w611142 b 9))
    have hn : n ≤ b := by omega
    have hg' : g ≤ b := by omega
    have w570746 : 2 * (b * (4 * b + 1)) ≤ (b + 2) ^ 3 := by
      rcases Nat.lt_or_ge b 2 with h2 | h2
      · have hb1 : b = 1 := by omega
        subst hb1
        norm_num
      · nlinarith [Nat.mul_le_mul_right (b * b) h2]
    have : 2 * (n * (4 * g + 1)) ≤ (b + 2) ^ 3 := by
      calc 2 * (n * (4 * g + 1)) ≤ 2 * (b * (4 * b + 1)) := by gcongr
        _ ≤ (b + 2) ^ 3 := w570746
    exact this.trans (hb.trans (hb'.trans (w778249 _).le))
  have h₄ : ex (w531275 (g + n)) ≤ w090209 g n := by
    show ex (w531275 (g + n)) ≤ ex (ex (ex (w531275 (g + n))))
    exact (w778249 _).le.trans (w778249 _).le
  have h₅ : 3 * w090209 g n ≤ ex (w090209 g n) := by have := w767945 (w090209 g n); nlinarith
  have h₆ := w389996 h g n
  omega

private theorem w586498 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : v992012 s p) (hst : s ≤ t) :
    v992012 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem w304329 {R : Type} [CommRing R] {g n : ℕ} (M : v296206 R g n) :
    M.map (RingHom.id R) = M := by
  obtain ⟨⟨w658876, f⟩, val⟩ := M
  simp only [v296206.map, w569116.map, RingHom.coe_id, Function.id_comp, v296206.mk.injEq, w569116.mk.injEq, true_and,
    and_true]
  funext j
  ext l
  simp

private theorem w348911 {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem w602170 {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g n N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → v185394 n}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def w914047 (g n : ℕ) (S₀ S : Finset ℕ) (co : Fin N → v185394 n)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : v296206 L g n), M.w232148 S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (M.map ρ).w869807 S b D ∧ D.v493246 ∘ co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem w511190 (hP : w914047 g n S₀ S co P) {L : Type} [Field L] [CharZero L]
    (M : v296206 L g n) (hM : M.w232148 S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (M.v493246 ∘ co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, M.w869807 S b D ∧ D.v493246 ∘ co = z := by
  have w759487 : ∀ b : Fin (2 * g) → L, (∃ D, M.w869807 S b D ∧ D.v493246 ∘ co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (M.v493246 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [w304329, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) M hM z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (w759487 _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (w759487 b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem w864514 (hg : 0 < g) (w862524 : w541206.w753846) (w902584 : w541206.v722125) (hML : w112589)
    (hP : w914047 g n S₀ S co P) {L : Type} [Field L] [CharZero L] (M : v296206 L g n) (hM : M.w232148 S₀)
    (w : Fin N ⊕ Fin (2 * g + 3) → L) (hw : ∀ i, aeval (Sum.elim (M.v493246 ∘ co) w) (P i) = 0)
    (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (w573381 : ∀ i, ∑ l, v l * aeval (Sum.elim (M.v493246 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (M.v493246 ∘ co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := w348911 (Sum.elim (M.v493246 ∘ co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have w167635 : Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (M.v493246 ∘ co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [w167635]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v w573381
  have w740289 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have w947525 := hML L g n M hg hM.2
  have w428092 : (M.map ρ).v225906 := (w947525.2.2.2.2.2.2 (DualNumber L) ρ).1
  have w050337 : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ M.v493246 ∘ co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (M.map ρ).w869807 S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.v493246 ∘ co = z t := fun t ht =>
    (hP L _ ρ M hM (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, w341762, hz₀⟩ := w050337 0 h₀
  obtain ⟨D₁, w731726, hz₁⟩ := w050337 v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    w902584 (DualNumber L) g (M.map ρ).tow569116 D₁.tow569116 D₀.tow569116 S _ _ _ hg w740289 w428092.1 hI
      (fun h => Ideal.mem_span_singleton.2 (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h))))
        (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      w731726.1 w341762.1
  have w459568 : D₁.tow569116 = D₀.tow569116 :=
    ((w862524 (DualNumber L) g (M.map ρ).tow569116 hg w740289 w428092.1).1 S _ D₀.tow569116 w341762.1.1).2.1 D₁.tow569116
      (hb ▸ w731726.1.1)
  have w107972 : D₁.val = D₀.val := by
    have w167770 : (M.map ρ).w869807 S (fun h => u 0 (Fin.castAdd 3 h)) ⟨D₀.tow569116, D₁.val⟩ := by
      rw [← w459568, ← hb]; exact w731726
    exact ((hML (DualNumber L) g n (M.map ρ) hg w428092).2.2.2.2.2.1 w740289 S _ D₀.tow569116 w341762.1).unique w167770 w341762
  have hD : D₁ = D₀ := by
    obtain ⟨C₁, v₁⟩ := D₁
    obtain ⟨C₀, v₀⟩ := D₀
    simp only at w459568 w107972
    rw [w459568, w107972]
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ M hM (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact w602170 (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact w602170 (congrFun hb h)
    | right j => exact w602170 (congrFun hu j)

attribute [local irreducible] w531275 small w090209

theorem w306778 : w608364 := by
  intro w386925 hML w462405 w793388 w611545 G G' w513829 g n S₀ hg w209012
  classical
  let co : Fin (w740608 g n).card → v185394 n := fun p => ((w740608 g n).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (w740608 g n).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = w740608 g n := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((w740608 g n).equivFin.symm p).2
    · intro hx; exact ⟨(w740608 g n).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (w147810 g)
  have hmem : ∀ S, S ∈ cells ↔ w147810 g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, w147810 g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 w209012⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have w417500 : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have w456618 : Set.range cell = {S | w147810 g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (w147810 g)
  obtain ⟨E, w148147, hE⟩ := w462405 g n _ S₀ co hg w209012 hinj hrange
  choose δ w016309 hδ using fun i => w793388 g n _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => w611545 g n _ S₀ co hg w209012 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(w740608 g n).card, 2 * g + 3, cells.card, w090209 g n, fun p => (co p).v668546, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ w767092 g n, base, E, P, δ⟩
  have hsize := v022012 w513829 g n cells.card S₀ hg w209012 hr
  have w598753 : w090209 g n ≤ G' (g + n) := by omega
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, w417500, w456618⟩,
    hE, fun L _ _ M hM z => w511190 (hP z.1) M hM z.2,
    fun L _ _ M S b hM hb v w573381 =>
      w864514 hg w386925.cells.w628867 w386925.cells.w199536 hML (hP S) M hM b hb v w573381,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨w586498 (w148147 i) w598753, fun S =>
      ⟨w586498 (hPb S i) w598753, w586498 (w016309 S i) w598753⟩⟩⟩
  show 2 * (w740608 g n).card + (2 * g + 3) + cells.card + w090209 g n + small g + small g * (1 + ∑ i ∈ S₀, i) ≤
    G' (g + n)
  exact hsize

end w439130.w705092.w494574.w911996
