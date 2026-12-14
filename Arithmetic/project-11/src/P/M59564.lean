import P.M67569
import P.M11606

section

noncomputable section

namespace w403962.w820376.w057328

open MvPolynomial w548559 w357961.w560388.w846893 w820376.v758221
  w820376.v758221.w031176
open w820376.w057328.w250240

section w817985

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {s : ℕ}

private theorem w154276 (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (f i)).det.map (WittVector.constantCoeff (p := p) (R := K)) =
      (w756643 p f).det := by
  rw [RingHom.map_det]
  rfl

private theorem w060981 {m : ℕ} (v : Fin s × Fin m) : 0 < w759676.w087422 p v := by
  unfold w759676.w087422
  have := (Fact.out : p.Prime).pos
  positivity

private theorem w133494 {g : ℕ} (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (i l : Fin s) : (w756643 p f i l).totalDegree ≤ g :=
  (Finset.sup_mono (support_map_subset _ _)).trans ((v758221.w031176.w585398 l (f
      i)).trans (hf i))

open Classical in
private def pre {R F : Type} [CommRing R] [CommRing F] [Algebra R F] (r : F) : R :=
  if h : ∃ a : R, algebraMap R F a = r then h.choose else 0

private theorem w983638 {R F : Type} [CommRing R] [CommRing F] [Algebra R F] {r : F}
    (h : ∃ a : R, algebraMap R F a = r) : algebraMap R F (pre r) = r := by
  unfold pre
  split_ifs
  exact h.choose_spec

private theorem w962764 {R F : Type} [CommRing R] [CommRing F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F)) : pre (0 : F) = (0 : R) :=
  hinj (by rw [w983638 ⟨0, map_zero _⟩, map_zero])

end w817985

section Bounds

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem w368172 {t g : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K))
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) (hΔ : (w756643 p f).det ≠ 0) (k : ℕ) (hk : k < m)
    (i : Fin (t + 1)) :
    w397947 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (w739323 (w619721 (FractionRing (MvPolynomial (Fin (t + 1)) K))) (w759676.w087422 p)
            1).F
        ((((1 : ℕ) : ℤ) * (k + 1) - ((0 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1)) ∧
      w397947 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (w739323 (w050600 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (w756643 p f).det)
          (w759676.w087422 p) 0).F ((((2 : ℕ) : ℤ) * (k + 1) - ((1 : ℕ) : ℤ)) * (p : ℤ) ^ (k +
              1)) ∧
      w397947 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m k i ∈
        (w739323 (w250240.w100584 (L := FractionRing (MvPolynomial (Fin (t + 1)) K)) (w756643 p
            f).det hΔ)
          (w759676.w087422 p) 0).F
        ((((2 * (t + 1) * g : ℕ) : ℤ) * (k + 1) - (((t + 1) * g : ℕ) : ℤ)) *
          (p : ℤ) ^ (k + 1)) := by
  classical
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (w756643 p f).det with w963605
  set d : F := algebraMap R F Δ with hd
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have w579870 : d ≠ 0 := fun h => hΔ (hinj (by rw [← hd, h, map_zero]))
  have : CharP (w759676.w049458 F (t + 1) m) p :=
    charP_of_injective_algebraMap (algebraMap K (w759676.w049458 F (t + 1) m)).injective p
  set S := w759676.w049458 F (t + 1) m with hS
  have w234599 : ∀ r : K, algebraMap K S r = C (algebraMap K F r) := fun r => by
    rw [MvPolynomial.algebraMap_apply]
  have w997474 : ∀ {x : ℤ} (r : F), 0 ≤ x → r ∈ (w619721 F).F x := fun r hx h => absurd h (by omega)
  have hadj : ∀ i l, ((w756643 p f).adjugate i l).totalDegree ≤ t * g := fun i l => by
    simpa using w738138 (w756643 p f) (w133494 f hf) i l
  have hinv : ∀ k i l, w857413 p f k i l * d ^ p ^ (k + 1) =
      algebraMap R F ((w756643 p f).adjugate i l ^ p ^ (k + 1)) := fun k i l => by
    rw [w857413, map_pow, ← mul_pow]
    congr 1
    change (d⁻¹ * _) * d = _
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ w579870, one_mul]
  have hYX : ∀ k (l : Fin (t + 1)) (hk : k < m), w171756 (F := F) m k l = X (l, ⟨k, hk⟩) :=
    fun k l hk => by simp only [w171756, hk, dite_true]
  have w480655 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have w711153 : ∀ {x : ℤ} (r : F) (a : R), 0 ≤ x → r * d ^ x.toNat = algebraMap R F a →
      r ∈ (w050600 (L := F) Δ).F x := fun r a hx h => ⟨fun h' => absurd h' (by omega), a, h⟩
  have w299993 : ∀ {x : ℤ} (r : F) (e : ℕ) (a : R), r * d ^ e = algebraMap R F a →
      (a.totalDegree : ℤ) ≤ x + e * Δ.totalDegree → r ∈ (w250240.w100584 (L := F) Δ hΔ).F x :=
    fun r e a h h' => ⟨e, a, h, Or.inl h'⟩
  have w205450 : ∀ r : K, algebraMap K F r = algebraMap R F (algebraMap K R r) := fun r =>
    IsScalarTower.algebraMap_apply K R F r
  have w419551 : ∀ k : ℕ, ((1 : ℕ) : ℤ) * (p : ℤ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℤ) := fun k => by
    push_cast; ring
  refine ⟨w627621 (F := F) p f g hf m _ (w405972 (w339088 F) _ _)
    (fun r => by rw [w234599]; exact w890533 _ _ (w997474 _ le_rfl)) 0 1 0 0
    (fun l => w890533 _ _ (w997474 _ le_rfl))
    (fun k i l => w890533 _ _ (w997474 _ (by simp)))
    (fun k l hk => by
      rw [hYX k l hk]
      convert w300543 (w619721 F) (w759676.w087422 p) 1 (l, ⟨k, hk⟩) using 2
      simp [w759676.w087422])
    (by omega) (by omega) k hk i, ?_, ?_⟩
  · refine w627621 (F := F) p f g hf m _ (w405972 (w374907 Δ) _ _)
      (fun r => by
        rw [w234599]
        exact w890533 _ _ (w711153 _ (algebraMap K R r) le_rfl (by simp [w205450])))
      0 2 1 1
      (fun l => w890533 _ _ (w711153 _ (X l) le_rfl (by simp; rfl)))
      (fun k i l => w890533 _ _ (by
        rw [w419551]
        exact w711153 _ _ (by positivity) (by rw [Int.toNat_natCast]; exact hinv k i l)))
      (fun k l hk => by
        rw [hYX k l hk]
        refine w405972 (w374907 Δ) _ _ ?_
          (w300543 (w050600 (L := F) Δ) (w759676.w087422 p) 0 _)
        have := w480655 k
        push_cast
        nlinarith)
      (by omega) (by omega) k hk i
  · refine w627621 (F := F) p f g hf m _ (w405972 (w994173 Δ hΔ) _ _)
      (fun r => by
        rw [w234599]
        exact w890533 _ _ (w299993 _ 0 (algebraMap K R r) (by simp [w205450])
          (by
            change ((C r : MvPolynomial (Fin (t + 1)) K).totalDegree : ℤ) ≤ _
            simp)))
      1 (2 * (t + 1) * g) ((t + 1) * g) (t * g)
      (fun l => w890533 _ _ (w299993 _ 0 (X l) (by simp; rfl) (by simp [totalDegree_X])))
      (fun k i l => w890533 _ _ (w299993 _ _ _ (hinv k i l) (by
        have h1 := totalDegree_pow ((w756643 p f).adjugate i l) (p ^ (k + 1))
        have h2 := hadj i l
        have h3 : ((((w756643 p f).adjugate i l ^ p ^ (k + 1)).totalDegree : ℕ) : ℤ) ≤
            ((p ^ (k + 1) * (t * g) : ℕ) : ℤ) := by
          exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
        push_cast at h3 ⊢
        nlinarith [w480655 k])))
      (fun k l hk => by
        rw [hYX k l hk]
        refine w405972 (w994173 Δ hΔ) _ _ ?_
          (w300543 (w250240.w100584 (L := F) Δ hΔ) (w759676.w087422 p) 0 _)
        have := w480655 k
        push_cast
        rw [zero_mul]
        refine mul_nonneg ?_ this.le
        nlinarith [mul_nonneg (mul_nonneg (Int.natCast_nonneg t) (Int.natCast_nonneg g))
          (Int.natCast_nonneg k), mul_nonneg (Int.natCast_nonneg g) (Int.natCast_nonneg k),
          Int.natCast_nonneg g])
      (Nat.le_of_eq (by ring)) (Nat.le_of_eq (by ring)) k hk i

end Bounds

section w847414

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem w951558 {t : ℕ}
    (f : Fin (t + 1) → MvPolynomial (Fin (t + 1)) (WittVector p K)) (m : ℕ)
    (hΔ : (w756643 p f).det ≠ 0)
    (η : Fin (t + 1) × Fin m → w759676.w049458 (MvPolynomial (Fin (t + 1)) K) (t + 1) m)
    (hη : ∀ v, map (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K))) (η v) =
      C (algebraMap _ (FractionRing (MvPolynomial (Fin (t + 1)) K)) (w756643 p f).det ^ (2 *
          w759676.w087422 p v)) *
        w397947 (F := FractionRing (MvPolynomial (Fin (t + 1)) K)) p f m v.2 v.1)
    (A : Type) [CommRing A] [Algebra K A] (x : w300491 p (Fin (t + 1)) A) (v : Fin (t + 1) × Fin m) :
    aeval (fun l => (x l).coeff 0) (w756643 p f).det ^ (2 * w759676.w087422 p v) * (x v.1).coeff
        (v.2 + 1) =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (w759676.w092630 p K x (f v'.1)).coeff (v'.2 + 1)) (η v) := by
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  set Δ := (w756643 p f).det with w963605
  obtain ⟨hι, hgen⟩ := w770542 p f hΔ m v.2 v.2.2 v.1
  set U := MvPolynomial (Fin (t + 1) × ℕ) K with hU
  let ρ : R →+* U := (rename fun l : Fin (t + 1) => (l, 0)).toRingHom
  let w349486 : Fin (t + 1) × Fin m → U := fun v' =>
    (w759676.w092630 p K (w797221 p (t + 1)) (f v'.1)).coeff (v'.2 + 1)
  have hcomp : (algebraMap U (FractionRing U)).comp ρ =
      (IsFractionRing.lift hι).comp (algebraMap R F) :=
    RingHom.ext fun r => by
      rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
      rfl
  have w301807 : rename
      (fun l : Fin (t + 1) => (l, 0)) Δ ^ (2 * w759676.w087422 p v) * X (v.1, (v.2 : ℕ) + 1) =
      eval₂ ρ w349486 (η v) := by
    apply IsFractionRing.injective U (FractionRing U)
    rw [eval₂_comp_left, hcomp, ← eval₂_map, hη, eval₂_mul, eval₂_C]
    erw [hgen]
    rw [map_mul, map_pow, map_pow, IsFractionRing.lift_algebraMap]
    rfl
  let ψ : U →ₐ[K] A := aeval fun w265582 : Fin (t + 1) × ℕ => (x w265582.1).coeff w265582.2
  have w727592 : ∀ l n, ψ (X (l, n)) = (x l).coeff n := fun l n => aeval_X (R := K) _ _
  have w148321 : (ψ : U →+* A).comp ρ = (aeval fun l => (x l).coeff 0).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (rename _ (C r)) = aeval _ (C r)
      rw [rename_C]
      change aeval (R := K) (fun w265582 : Fin (t + 1) × ℕ => (x w265582.1).coeff w265582.2) (C r) = _
      rw [aeval_C, aeval_C]
    · intro l
      change ψ (rename _ (X l)) = aeval _ (X l)
      rw [rename_X, w727592, aeval_X]
  have w742733 : ∀ v', ψ (w349486 v') = (w759676.w092630 p K x (f v'.1)).coeff (v'.2 + 1) := by
    intro v'
    have w428092 := w656950 p ψ (w797221 p (t + 1)) (f v'.1)
    have hx : (fun l => WittVector.map (ψ : U →+* A) (w797221 p (t + 1) l)) = x := by
      funext l
      refine WittVector.ext fun n => ?_
      rw [WittVector.map_coeff]
      exact w727592 l n
    rw [hx] at w428092
    rw [← w428092, WittVector.map_coeff]
    rfl
  have e1 : ψ (rename (fun l : Fin (t + 1) => (l, 0)) Δ) = aeval (fun l => (x l).coeff 0) Δ := by
    rw [show ψ = aeval (fun w265582 : Fin (t + 1) × ℕ => (x w265582.1).coeff w265582.2) from rfl, aeval_rename]
    rfl
  rw [← e1, ← w727592, ← map_pow, ← map_mul, w301807, ← AlgHom.coe_toRingHom, eval₂_comp_left, w148321]
  congr 1
  funext v'
  exact w742733 v'

end w847414

theorem w749589 : w266209 := by
  intro p _ K _ _ s m g f hf
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun _ => 0, fun v => v.1.elim0, fun A _ _ x v => v.1.elim0⟩
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have w971519 : ∀ (A : Type) [CommRing A] [Algebra K A] (x : w300491 p (Fin (t + 1)) A),
      (w759676.w092630 p K x (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 =
        aeval (fun l => (x l).coeff 0) (w756643 p f).det := by
    intro A _ _ x
    rw [w101709, w154276]
  by_cases hΔ : (w756643 p f).det = 0
  · refine ⟨fun _ => 0, fun v => ⟨fun a ha => by simp at ha, fun b => by simp⟩,
      fun A _ _ x v => ?_⟩
    rw [w971519, hΔ, map_zero, zero_pow (by have := w060981 (p := p) v; omega), zero_mul, eval₂_zero]
  set R := MvPolynomial (Fin (t + 1)) K with hR
  set F := FractionRing R with hF
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  set Δ := (w756643 p f).det with w963605
  set d : F := algebraMap R F Δ with hd
  have w480655 : ∀ k : ℕ, (0 : ℤ) < (p : ℤ) ^ (k + 1) := fun k => by
    have := (Fact.out : p.Prime).pos
    positivity
  have hδ : (Δ.totalDegree : ℤ) ≤ (t + 1) * g := by
    have := w890529 (w756643 p f) (fun _ => g) (w133494 f hf)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact_mod_cast this
  have w591657 : ∀ v : Fin (t + 1) × Fin m,
      ((w759676.w087422 p v : ℕ) : ℤ) = (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1) :=
          fun v => by
    simp [w759676.w087422]
  let ξ : Fin (t + 1) × Fin m → w759676.w049458 F (t + 1) m :=
      fun v => w397947 (F := F) p f m v.2 v.1
  let w005195 : Fin (t + 1) × Fin m → w759676.w049458 F (t + 1) m :=
      fun v => C (d ^ (2 * w759676.w087422 p v)) * ξ v
  have key : ∀ (c : F) (z : ℤ) (N : ℕ), z ≤ N → (∃ a : R, c * d ^ z.toNat = algebraMap R F a) →
      ∃ a : R, algebraMap R F a = d ^ N * c := by
    rintro c z N hz ⟨a, ha⟩
    have w830813 : z.toNat ≤ N := by omega
    refine ⟨a * Δ ^ (N - z.toNat), ?_⟩
    rw [map_mul, map_pow, ← ha, ← hd, ← Nat.add_sub_cancel' w830813, pow_add, Nat.add_sub_cancel' w830813]
    ring
  have hexists : ∀ v b, ∃ a : R, algebraMap R F a = (w005195 v).coeff b := by
    intro v b
    obtain ⟨-, h⟩ := (w368172 f hf m hΔ v.2 v.2.2 v.1).2.1 b
    have := key _ _ (2 * w759676.w087422 p v) ?_ h
    · change ∃ a, _ = (C (d ^ (2 * w759676.w087422 p v)) * ξ v).coeff b
      rw [coeff_C_mul]
      exact this
    · have := w480655 v.2
      have hw := w591657 v
      push_cast
      nlinarith
  let η : Fin (t + 1) × Fin m → w759676.w049458 R (t + 1) m := fun v =>
    ∑ b ∈ (w005195 v).support, monomial b (pre ((w005195 v).coeff b))
  have w528013 : ∀ v b, (η v).coeff b = pre ((w005195 v).coeff b) := by
    intro v b
    simp only [η, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hb
    · rfl
    · rw [notMem_support_iff.1 hb, w962764 hinj]
  have w008857 : ∀ v, map (algebraMap R F) (η v) = w005195 v := fun v => by
    ext b
    rw [coeff_map, w528013, w983638 (hexists v b)]
  refine ⟨η, fun v => ⟨?_, fun b => ?_⟩, fun A _ _ x v => ?_⟩
  · intro a ha
    rw [mem_support_iff, w528013] at ha
    have hc : (ξ v).coeff a ≠ 0 := fun h0 => ha (by
      change pre (R := R) ((C (d ^ (2 * w759676.w087422 p v)) * ξ v).coeff a) = 0
      rw [coeff_C_mul, h0, mul_zero, w962764 hinj])
    by_contra hlt
    rw [not_le] at hlt
    refine hc ((w368172 f hf m hΔ v.2 v.2.2 v.1).1 a ?_)
    have h1 := (Nat.cast_lt (α := ℤ)).2 hlt
    rw [w591657] at h1
    push_cast at h1 ⊢
    linarith
  · rw [w528013]
    have hr := (w368172 f hf m hΔ v.2 v.2.2 v.1).2.2 b
    have ha : (ξ v).coeff b * d ^ (2 * w759676.w087422 p v) = algebraMap R F (pre ((w005195 v).coeff
        b)) := by
      rw [w983638 (hexists v b)]
      change _ = (C (d ^ (2 * w759676.w087422 p v)) * ξ v).coeff b
      rw [coeff_C_mul, mul_comm]
    rcases w078997 Δ hΔ hr ha with h | h
    · have h4 : ((pre (R := R) ((w005195 v).coeff b)).totalDegree : ℤ) ≤
          ((4 * (t + 1) * g * w759676.w087422 p v : ℕ) : ℤ) := by
        have hw := w591657 v
        have hq := w480655 v.2
        have w472162 := mul_le_mul_of_nonneg_left hδ
          (by positivity : (0 : ℤ) ≤ 2 * (((v.2 : ℕ) : ℤ) + 1) * (p : ℤ) ^ ((v.2 : ℕ) + 1))
        push_cast at h ⊢
        rw [hw] at h ⊢
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℤ) ≤ (t : ℤ) + 1)
          (Int.natCast_nonneg g)) hq.le]
      have h5 : 4 * (t + 1) * g * w759676.w087422 p v ≤ 4 * (t + 1 + 1) * (g + 1) *
          w759676.w087422 p v := by
        gcongr <;> omega
      exact (Nat.cast_le.1 h4).trans h5
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
  · rw [w971519]
    exact w951558 f m hΔ η w008857 A x v

end w403962.w820376.w057328
