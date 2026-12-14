import P.M04187
import P.M48751
import P.M53352

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.V w439130.V.v817492 w439130.V.w618655 w439130.V.w618655.w450958
open w351061 (ht)
open Fintype (card)

namespace w287485

theorem w417466 {R R' γ ι : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (c : γ → R) (x : ι → R) (Θ : R)
    (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : φ (w930919 c x Θ f) = w930919 (φ ∘ c) (φ ∘ x) (φ Θ) f := by
  unfold w930919
  rw [Polynomial.hom_eval₂]
  congr 1
  refine MvPolynomial.ringHom_ext (fun m => by simp [w021680]) fun i => ?_
  cases i <;> simp [w021680]

section Point
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem w695099 (hz : w439130.V.w214750.v547350 z) {y : K} (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    y⁻¹ ∈ z.A ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have hi := hz y hy h
  have hy0 : y ≠ 0 := fun h0 => h (by rw [h0]; exact v767216 z)
  have e := v939105 z hy hi
  rw [mul_inv_cancel₀ hy0, v511997] at e
  exact ⟨hi, (inv_eq_of_mul_eq_one_right e.symm).symm⟩

theorem v834441 (hz : w439130.V.w214750.v547350 z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, w573381⟩ := w695099 z hz hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, v939105 z hx hi, w573381]
  exact ⟨z.A.mul_mem hx hi, rfl⟩

theorem v204003 [CharZero K] [CharZero F] (hz : w439130.V.w214750.v547350 z) (q : ℚ) :
    algebraMap ℚ K q ∈ z.A ∧ z.val (algebraMap ℚ K q) = algebraMap ℚ F q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem z.A _
  have w672845 : z.val ((q.den : ℕ) : K) ≠ 0 := by rw [v009364]; exact Nat.cast_ne_zero.2 q.den_nz
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem z.A _
  have e : algebraMap ℚ K q = (q.num : K) / (q.den : K) := by rw [← Rat.cast_def]; exact eq_ratCast _ q
  obtain ⟨h1, h2⟩ := v834441 z hz hn hd w672845
  rw [e, h2, v245946, v009364, eq_ratCast (algebraMap ℚ F) q, Rat.cast_def]
  exact ⟨h1, rfl⟩

end Point

theorem w385043 {K F γ ι : Type} [Field K] [Field F] (z : w439130.V.v294081 K F) (c : γ → K) (x : ι → K) (Θ : K)
    (hc : ∀ k, c k ∈ z.A) (hx : ∀ i, x i ∈ z.A) (hΘ : Θ ∈ z.A) (f : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c x Θ f ∈ z.A ∧ z.val (w930919 c x Θ f) = w930919 (z.val ∘ c) (z.val ∘ x) (z.val Θ) f := by
  have e : ((w930919 (fun k => (⟨c k, hc k⟩ : z.A)) (fun i => ⟨x i, hx i⟩) ⟨Θ, hΘ⟩ f : z.A) : K) =
      w930919 c x Θ f := w417466 z.A.subtype _ _ _ f
  refine ⟨by rw [← e]; exact Subtype.coe_prop _, ?_⟩
  rw [← e, v013988, w417466]
  congr 1
  · funext k; exact (v013988 z ⟨c k, hc k⟩).symm
  · funext i; exact (v013988 z ⟨x i, hx i⟩).symm
  · exact (v013988 z ⟨Θ, hΘ⟩).symm

def w063694 {γ : Type} {s : ℕ} : Option (γ ⊕ Fin s) → γ ⊕ Option (Fin s) :=
  fun o => o.elim (.inr none) (Sum.map id some)

theorem w418332 {γ S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (Θ : S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : w930919 c t Θ f =
      w021680 c (fun o : Option (Fin s) => o.elim Θ t) (rename w063694 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) := by
  have w573381 : Sum.elim c (fun o : Option (Fin s) => o.elim Θ t) ∘ w063694 = fun o => o.elim Θ (Sum.elim c t) := by
    funext o
    rcases o with _ | k | i <;> rfl
  rw [w439130.v262029.w988133.w233111.w271138.w968632, aeval_rename, w573381,
    w439130.v262029.w988133.w233111.w271138.w251881]

theorem w355620 (L : ℕ) : size (L + 3) = size L ^ 8 := by
  unfold size
  rw [pow_add, pow_mul]
  norm_num

theorem w586520 {L m : ℕ} (h : m ≤ 64 * size L ^ 2) : m ≤ size (L + 3) := by
  rw [w355620]
  have w911673 : 64 ≤ size L ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ size L ^ 6 := Nat.pow_le_pow_left (w366709 L) 6
  calc m ≤ 64 * size L ^ 2 := h
    _ ≤ size L ^ 6 * size L ^ 2 := Nat.mul_le_mul_right _ w911673
    _ = size L ^ 8 := by ring

theorem w366423 {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ} (h : 𝒢.w131981 a X L k) (ha : a ≤ L')
    (hL : L' + w353121 a k' ≤ L + w353121 a k) : 𝒢.w131981 a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hs => h.2.2.2 H hH (w920146 (by have := h.2.2.1; omega) le_rfl (w666759 hL) hs)⟩

theorem w022669 {F : Type} [Field F] [CharZero F] (𝒢 : Germ F) (w333706 : w311652) (w586463 : w004022)
    {γ : Type} [Fintype γ] {a X L s N : ℕ} (j : Fin s ≃ Fin 𝒢.s) (c : γ → ℚ) (ϑ : 𝒢.K) (hr : 𝒢.w131981 a X L 3)
    (hγ : card γ ≤ size (L + 3)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (w370961 : 𝒢.w799124 X L ϑ)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (hf : w596923 N f) (hN : 2 * N + 1 ≤ size (L + 3))
    (h0 : w930919 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ≠ 0) :
    𝒢.z.val (w930919 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) ≠ 0 := by
  have hX : 2 ≤ X := hr.2.2.1
  have hX1 : 1 ≤ X := by omega
  have w073567 : a ≤ L := hr.2.1
  have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
  have hsj : s = 𝒢.s := by simpa using Fintype.card_congr j
  have hT := ((w333706 F 𝒢 a X L).2.1 hX).2
  have hP := w586463 F γ (Option (Fin s)) 𝒢 a X (L + 3) c (fun o => o.elim ϑ (𝒢.T ∘ j))
    (rename w063694 ((optionEquivLeft ℤ (γ ⊕ Fin s)).symm f)) hr.1 (by omega) hX
    (by rw [Fintype.card_option, Fintype.card_fin]; have := hr.1; omega) hγ
    (fun k => (hc k).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w666759 (by omega)) w463900))
    (fun o => by
      rcases o with _ | i
      · exact 𝒢.w781718 hX1 le_rfl (by omega) w370961
      · exact 𝒢.w781718 hX1 le_rfl (by omega) (hT (j i)))
    (w586498 hN (w903527
      (w439130.v262029.w988133.w233111.w271138.w986268 hf) _))
  rw [← w418332] at hP
  have w262821 : 𝒢.w131981 a X (L + 3 + w353121 a 2) 0 := by
    refine w366423 𝒢 hr (by omega) ?_
    have h3 : w353121 a 3 = 1000 * (a + 1) * w353121 a 2 := w441069 a 2
    have h1 := w216371 a 2
    have h2 : w353121 a 2 ≤ (a + 1) * w353121 a 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [w231645, h3, mul_assoc]
    generalize (a + 1) * w353121 a 2 = Q at h2 ⊢
    omega
  exact ((w333706 F 𝒢 a X (L + 3 + w353121 a 2)).2.2.2.2.1 _ w262821 hP).1 h0

theorem w798712 (w868476 : w439130.v262029.w988133.v645707.w564701) {γ σ S : Type} [Fintype γ] [Fintype σ]
    [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) (D : Derivation ℤ S S) (c : γ → S) (t : Fin s → S)
    (ϑ : S) (h : 𝒮.v703907 c t ϑ) (l : σ ⊕ Fin r) :
    D (𝒮.v724479 c t ϑ l) / 𝒮.v724479 c t ϑ l = 𝒮.w481404 c t ϑ (Sum.elim (D ∘ c) (D ∘ t)) l := by
  obtain ⟨hW, hW', hx⟩ := h
  have hB : w930919 c t ϑ 𝒮.B ≠ 0 := fun h0 => hx l (by simp [w156643.v724479, h0])
  have hA : w930919 c t ϑ (𝒮.A l) ≠ 0 := fun h0 => hx l (by simp [w156643.v724479, h0])
  have hxl := hx l
  have key : 𝒮.v724479 c t ϑ l * w930919 c t ϑ 𝒮.B = w930919 c t ϑ (𝒮.A l) := by
    simp [w156643.v724479, div_mul_cancel₀ _ hB]
  have hD := congrArg D key
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hD
  simp only [w156643.w481404, ← w868476 γ σ S s r 𝒮 D c t ϑ _ hW hW']
  field_simp
  rw [← hD, ← key]
  ring

theorem w627627 {K F γ σ : Type} [Field K] [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (z : w439130.V.v294081 K F) (hz : w439130.V.w214750.v547350 z) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K)
    (ϑ : K) (hc : ∀ k, c k ∈ z.A) (ht : ∀ i, t i ∈ z.A) (w370961 : ϑ ∈ z.A) (hK : 𝒮.v703907 c t ϑ)
    (hF : 𝒮.v703907 (z.val ∘ c) (z.val ∘ t) (z.val ϑ)) (w : γ ⊕ Fin s → K) (hw : ∀ k, w k ∈ z.A) (l : σ ⊕ Fin r) :
    z.val (𝒮.w481404 c t ϑ w l) = 𝒮.w481404 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) (z.val ∘ w) l := by
  have w573381 := w385043 z c t ϑ hc ht w370961
  rw [w439130.v262029.w988133.v645707.w470080.w372359 𝒮 hK,
    w439130.v262029.w988133.v645707.w470080.w372359 𝒮 hF]
  have hN := v082918 z Finset.univ
    (fun k => w k * w930919 c t ϑ (w439130.v262029.w988133.v645707.w470080.w136368 𝒮 k l))
    fun k _ => z.A.mul_mem (hw k) (w573381 _).1
  have hm := z.A.mul_mem (w573381 (𝒮.A l)).1 (w573381 𝒮.B).1
  have w866059 : w439130.v262029.w988133.v645707.w470080.v198511 𝒮 c t ϑ l ∈ z.A ∧
      z.val (w439130.v262029.w988133.v645707.w470080.v198511 𝒮 c t ϑ l) =
        w439130.v262029.w988133.v645707.w470080.v198511 𝒮 (z.val ∘ c) (z.val ∘ t) (z.val ϑ) l := by
    unfold w439130.v262029.w988133.v645707.w470080.v198511
    refine ⟨z.A.mul_mem hm (w573381 _).1, ?_⟩
    rw [v939105 z hm (w573381 _).1, v939105 z (w573381 _).1 (w573381 _).1, (w573381 _).2, (w573381 _).2, (w573381 _).2]
  have hD0 : z.val (w439130.v262029.w988133.v645707.w470080.v198511 𝒮 c t ϑ l) ≠ 0 := by
    rw [w866059.2]
    exact w439130.v262029.w988133.v645707.w470080.v137001 𝒮 hF l
  rw [(v834441 z hz hN.1 w866059.1 hD0).2, hN.2, w866059.2]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [v939105 z (hw k) (w573381 _).1, (w573381 _).2]; rfl

section Values
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem w154390 (w370961 : ϑ ∈ 𝒢.z.A) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f ∈ 𝒢.z.A ∧
      𝒢.z.val (w930919 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ f) =
      w930919 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) f := by
  have hq := fun q : ℚ => v204003 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have h := w385043 𝒢.z (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1) (fun i => 𝒢.mem (j i)) w370961 f
  have w144612 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  rwa [w144612] at h

theorem w760954 (w333706 : w311652) (w586463 : w004022) (hr : 𝒢.w131981 a X L 3) (hu : 𝒢.v502187 a X L ξ)
    (hS : 𝒮.v074912 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X) (w370961 : 𝒢.w799124 X L ϑ)
    (hgen : w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ) :
    𝒮.v703907 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) ∧
      𝒮.v724479 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) = 𝒢.z.val ∘ ξ := by
  obtain ⟨-, -, hreg, w721131⟩ := hgen
  have w573381 := w154390 𝒢 j c ϑ w370961.1
  have hγ : card γ ≤ size (L + 3) := hS.1.trans (w666759 (by omega))
  have hg := w366709 L
  have w491883 : ∀ l, 𝒮.v724479 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) l = 𝒢.z.val (ξ l) := by
    intro l
    have hx := hreg.2.2 l
    have hB : w930919 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ 𝒮.B ≠ 0 := fun h0 => hx (by simp [w156643.v724479, h0])
    have w500740 := w022669 𝒢 w333706 w586463 j c ϑ hr hγ hc w370961 _ hS.2.2.1
      (w586520 (by nlinarith)) hB
    rw [← w721131]
    simp only [w156643.v724479]
    rw [(v834441 𝒢.z 𝒢.isLocal (w573381 (𝒮.A l)).1 (w573381 𝒮.B).1 w500740).2, (w573381 (𝒮.A l)).2, (w573381 𝒮.B).2]
  refine ⟨⟨?_, ?_, fun l => ?_⟩, funext w491883⟩
  · rw [← (w573381 𝒮.W).2, hreg.1, v767216]
  · rw [← (w573381 _).2]
    exact w022669 𝒢 w333706 w586463 j c ϑ hr hγ hc w370961 _
      (w439130.v262029.w988133.w233111.w271138.w008342 hS.2.1) (w586520 (by nlinarith))
      hreg.2.1
  · rw [w491883]
    exact (hu.2 l).2

end Values

section w534390
variable {F γ σ : Type} [Field F] [CharZero F] [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) {a X L s r : ℕ}
  (j : Fin s ≃ Fin 𝒢.s) (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K)

theorem w950913 (w868476 : w439130.v262029.w988133.v645707.w564701) (hgen : w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ)
    (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.w481404 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (Sum.elim 0 (Pi.single i 1)) l = 𝒢.D (j i) (ξ l) / ξ l := by
  obtain ⟨-, -, hreg, w721131⟩ := hgen
  have h := w798712 w868476 𝒮 ((𝒢.D (j i)).restrictScalars ℤ) _ _ _ hreg l
  have hw : Sum.elim (((𝒢.D (j i)).restrictScalars ℤ) ∘ (algebraMap ℚ 𝒢.K ∘ c))
      (((𝒢.D (j i)).restrictScalars ℤ) ∘ (𝒢.T ∘ j)) = (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) := by
    funext k
    rcases k with k | i'
    · exact (𝒢.D (j i)).map_algebraMap (c k)
    · change 𝒢.D (j i) (𝒢.T (j i')) = (Pi.single i 1 : Fin s → 𝒢.K) i'
      rw [𝒢.dual, Pi.single_apply]
      by_cases h' : i' = i
      · subst h'
        simp
      · have w713276 : j i ≠ j i' := fun e => h' (j.injective e).symm
        simp [h', w713276]
  rw [hw, w721131] at h
  exact h.symm

theorem w216002 (w868476 : w439130.v262029.w988133.v645707.w564701) (w333706 : w311652) (w586463 : w004022)
    (hr : 𝒢.w131981 a X L 3) (hu : 𝒢.v502187 a X L ξ) (hS : 𝒮.v074912 0 (size L)) (hc : ∀ k, ht (c k) ≤ size L * Real.log X)
    (w370961 : 𝒢.w799124 X L ϑ) (hgen : w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ) (i : Fin s) (l : σ ⊕ Fin r) :
    𝒮.w481404 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) (Sum.elim 0 (Pi.single i 1)) l =
      𝒢.w581994 𝒢.D ξ (j i) l / 𝒢.z.val (ξ l) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hq := fun q : ℚ => v204003 (K := 𝒢.K) 𝒢.z 𝒢.isLocal q
  have w144612 : 𝒢.z.val ∘ (algebraMap ℚ 𝒢.K ∘ c) = algebraMap ℚ F ∘ c := funext fun k => (hq (c k)).2
  have w920528 := (w760954 𝒢 j ξ 𝒮 c ϑ w333706 w586463 hr hu hS hc w370961 hgen).1
  have w056385 : ∀ k, (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k ∈ 𝒢.z.A ∧
      𝒢.z.val ((Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) k) =
        (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) k := by
    intro k
    rcases k with k | i'
    · exact ⟨𝒢.z.A.zero_mem, v767216 𝒢.z⟩
    · by_cases h : i' = i
      · subst h
        simp [v511997 𝒢.z]
      · simp [Pi.single_apply, h, v767216 𝒢.z]
  have hwv : 𝒢.z.val ∘ (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → 𝒢.K) =
      (Sum.elim 0 (Pi.single i 1) : γ ⊕ Fin s → F) := funext fun k => (w056385 k).2
  have w559697 := (w333706 F 𝒢 a X L).2.1 hX
  have hD := (w333706 F 𝒢 a X L).2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (𝒢.w594278 (by norm_num) hr) (hu.2 l).1
    fun i' => w559697.1.2 (j i) i'
  rw [← hwv, ← w144612, ← w627627 𝒢.z 𝒢.isLocal 𝒮 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ (fun k => (hq (c k)).1)
    (fun i' => 𝒢.mem (j i')) w370961.1 hgen.2.2.1 (by rw [w144612]; exact w920528) (Sum.elim 0 (Pi.single i 1))
    (fun k => (w056385 k).1) l, w950913 𝒢 j ξ 𝒮 c ϑ w868476 hgen,
    (v834441 𝒢.z 𝒢.isLocal hD.1 (hu.2 l).1.1 (hu.2 l).2).2]
  rfl

end w534390

open w439130.v262029.w988133.v645707.w470080 in
theorem w201074 (hR : w311652) (hP : w004022) {F γ σ : Type} [Field F] [CharZero F]
    [Fintype γ] [Fintype σ] [DecidableEq σ] (𝒢 : Germ F) (a X L s r : ℕ) (j : Fin s ≃ Fin 𝒢.s)
    (ξ : σ ⊕ Fin r → 𝒢.K) (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (ϑ : 𝒢.K) :
    𝒢.w131981 a X L 3 → 𝒢.v502187 a X L ξ → 𝒮.v074912 0 (size L) → (∀ k, ht (c k) ≤ size L * Real.log X) →
      𝒢.w799124 X L ϑ → w982677 𝒮 c (𝒢.T ∘ j) ϑ ξ →
        ∀ z : Fin (card σ) → γ → ℤ, (∀ b k, ht (z b k : ℚ) ≤ size L * Real.log X) →
          (𝒮.v862333 (algebraMap ℚ 𝒢.K ∘ c) (𝒢.T ∘ j) ϑ fun b k => (z b k : 𝒢.K)) →
            𝒮.v862333 (algebraMap ℚ F ∘ c) (𝒢.z.val ∘ 𝒢.T ∘ j) (𝒢.z.val ϑ) fun b k => (z b k : F) := by
  intro hr hu hS hc w370961 hgen z hz w477261
  have w920528 := (w760954 𝒢 j ξ 𝒮 c ϑ hR hP hr hu hS hc w370961 hgen).1
  set w430135 : γ ⊕ (Fin (card σ) × γ) → ℚ := Sum.elim c fun p => (z p.1 p.2 : ℚ) with w645461
  have w428092 : ∀ (E : Type) [Field E] [CharZero E], algebraMap ℚ E ∘ w430135 =
      Sum.elim (algebraMap ℚ E ∘ c) fun p : Fin (card σ) × γ => (z p.1 p.2 : E) := by
    intro E _ _
    rw [w645461, Sum.comp_elim]
    congr 1
    funext p
    simp
  obtain ⟨J, w513829⟩ := (w528807 𝒮 hgen.2.2.1 _).1 w477261
  have hK : w930919 (algebraMap ℚ 𝒢.K ∘ w430135) (𝒢.T ∘ j) ϑ (w976284 𝒮 J) ≠ 0 := by
    rw [w428092 𝒢.K]
    exact (w177737 𝒮 _ (fun b k => (z b k : 𝒢.K)) _ ϑ J).trans_ne w513829
  have hg := w366709 L
  have hσ : card σ ≤ size L := by
    have h1 := hu.1
    have h2 := hr.2.1
    have h3 := v986156 L
    rw [Fintype.card_sum] at h1
    omega
  have hγ : card γ ≤ size L := hS.1
  have w498177 := Nat.mul_le_mul hσ hγ
  have hσ2 := Nat.mul_le_mul_left (card σ) hσ
  have w216844 : card (γ ⊕ (Fin (card σ) × γ)) ≤ size (L + 3) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact w586520 (by nlinarith)
  have hN : 2 * (card σ * (13 * size L + 6 + card σ)) + 1 ≤ size (L + 3) :=
    w586520 (by nlinarith)
  have w671343 : ∀ k, ht (w430135 k) ≤ size L * Real.log X := by
    rintro (k | p)
    · exact hc k
    · exact hz p.1 p.2
  have w573381 := w022669 𝒢 hR hP j w430135 ϑ hr w216844 w671343 w370961 _
    (w082638 𝒮 hS J) hN hK
  rw [(w154390 𝒢 j w430135 ϑ w370961.1 _).2, w428092 F] at w573381
  exact (w528807 𝒮 w920528 _).2 ⟨J, (w177737 𝒮 _ (fun b k => (z b k : F)) _ _ J).symm.trans_ne w573381⟩


end w287485

theorem w445919 : w287485 := by
  intro w868476 w333706 _ w586463 F γ σ _ _ _ _ _ 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc w370961 hgen c' t
  obtain ⟨hreg, w721131⟩ := w287485.w760954 𝒢 j ξ 𝒮 c ϑ w333706 w586463 hr hu hS hc w370961 hgen
  exact ⟨hreg, w721131, fun i l => w287485.w216002 𝒢 j ξ 𝒮 c ϑ w868476 w333706 w586463 hr hu hS hc w370961 hgen i l,
    w287485.w201074 w333706 w586463 𝒢 a X L s r j ξ 𝒮 c ϑ hr hu hS hc w370961 hgen⟩

end w439130.V.w121505
