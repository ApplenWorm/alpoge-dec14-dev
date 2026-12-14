module
public import P.M69832
public import P.M54617
public import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g : ℕ}

private theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : w854558 a y x) : w854558 b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (w951798 (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem w759716 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (w759716 hG b n).trans (w424165 hG _)

private theorem w383997 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (w759716 hG b k)

private theorem w260009 {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (w573381 : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (w573381 l)

theorem w073921 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ}
    (w240261 : w786004 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, v992012 s (H i)) (w152520 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (w595136 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : w140969 G) [LinearOrder ι] (hg : ∀ i, w371276 (v108557 K (D i)) y)
    (w387345 : ∀ i, w164717 (v108557 K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (v108557 K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := v108557 K (D i)) y)) (Unit →₀ B'))
      (v100749.w058857 (RingHom.ker (aeval (R := v108557 K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, w748830, hsize⟩ := w240261
  set E : w198150 := w198150.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have w428092 : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have w767044 : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (w152520 i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (v108557 K (D i)).toSubring = w116803 N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [w428092]
        exact w260009 _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [w116803, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 w595136.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := w748830
  rw [Fintype.card_sum] at hcard
  have hw' : E.w889322 (G s) w' := by
    refine ⟨hτ.trans (w424165 hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (w951798 Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← w428092]
          exact w767044
        · rw [← w428092, map_one, ← hh, mul_inv_cancel₀ w767044]
      | some l => exact w077248 (w424165 hG s) (hsize (.inl l))
  have hy' : E.w889322 (G s) y :=
    ⟨hτ.trans (w424165 hG s), by omega, fun a => w077248 (w424165 hG s) (hsize (.inr a))⟩
  have w729139 : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (w383997 hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = w116803 N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        v100749.w712523 (v100749.w266051 (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (v100749.w058857 (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom w947021 B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' w595136.ne' w729139 hhom w947021 B' Unit q m hm
  exact key (v108557 K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => w668454 hy (hg i) c (w387345 i c)) B' q m
    ((w383997 hG (by norm_num : 2 ≤ 20) s).trans hm)

end w439130.w611278.w808686
