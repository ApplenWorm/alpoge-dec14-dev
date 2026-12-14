module
public import P.M15158

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem v190449 (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem w586498 {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : v992012 e Q)
    (he : e ≤ e') : v992012 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : w854558 e y a) (he : e ≤ e') : w854558 e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

private theorem w002415 {σ : Type} (e : ℕ) : v992012 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem w113298 (hS : v074912.v602443 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : w854558 e (P.x ∘ T) a) (hb : w854558 e (P.x ∘ T) b) :
    w854558 (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (w198646 P T hind) e a b ha hb).2.1

private theorem w794293 (hS : v074912.v602443 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : w854558 e (P.x ∘ T) a) : w854558 (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (w198646 P T hind) e a a ha ha).2.2.2.1

private theorem w828935 (hS : v074912.v602443 G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : w854558 e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    w854558 (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (w198646 P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem w635253 (hD : w798481.w360299 P T) :
    P.w965591 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.w107538 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.w965591, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem w032657 (hG : w767388 G) (hS : v074912.v602443 G) (hP : w260337 g P T)
    (hD : w798481.w360299 P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, w913216 g P.x (u l)) :
    (∀ b, w854558 (G^[6] g) (P.x ∘ T) (P.x b) ∧ w854558 (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, w854558 (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, w854558 (G^[6] g) (P.x ∘ T) (u l) ∧ w854558 (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, w854558 (G^[6] g) (P.x ∘ T) (P.w965591 (u ∘ I)) ∧
      w854558 (G^[6] g) (P.x ∘ T) (P.w965591 (u ∘ I))⁻¹ ∧
      w854558 (G^[6] g) (P.x ∘ T) (P.w965591 (u ∘ I') / P.w965591 (u ∘ I))) ∧
    ∀ j b, w854558 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      w854558 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have w715728 : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := v190449 hG g
  have h1 : G g ≤ G^[2] g := v190449 hG _
  have h2 : G^[2] g ≤ G^[3] g := v190449 hG _
  have h3 : G^[3] g ≤ G^[4] g := v190449 hG _
  have h4 : G^[4] g ≤ G^[5] g := v190449 hG _
  have h5 : G^[5] g ≤ G^[6] g := v190449 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, w854558 (G g) (P.x ∘ T) (P.x b) := fun b => w968506 (hx b) h0
  have hxi : ∀ b, w854558 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => w794293 hS hind (hx b)
  have w775088 : ∀ i b, w854558 (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact w113298 hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, w854558 (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (w198646 P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, w854558 (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => w794293 hS hind (hu1 l)
  have w887369 :
      ∀ j, (w198646 P T hind).w889322 (G g) (fun i => P.w107538 j ((w198646 P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change w854558 (G g) (P.x ∘ T) (P.w107538 j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using w828935 hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using w828935 hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, w854558 (G^[2] g) (P.x ∘ T) (P.w107538 j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (w198646 P T hind) (G g) (P.w107538 j) (u l) (w887369 j) (hu1 l)
  have w023342 : ∀ (I : Fin P.n → Fin t) i j,
      w854558 (G^[3] g) (P.x ∘ T) (P.w107538 j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact w113298 hS hind (hdu j _) (hui _)
  have w083319 : ∀ I : Fin P.n → Fin t, w854558 (G^[4] g) (P.x ∘ T) (P.w965591 (u ∘ I)) :=
    fun I => (hS.2.1 (w198646 P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => w023342 I i j)
  have w809691 : ∀ I : Fin P.n → Fin t, w854558 (G^[5] g) (P.x ∘ T) (P.w965591 (u ∘ I))⁻¹ :=
    fun I => w794293 hS hind (w083319 I)
  have w365541 : ∀ j b, w854558 (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (w198646 P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => w775088 i b)
      ⟨P.g j, 1, w586498 (hg j) (by omega), w002415 _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have w120891 : ∀ j b, w854558 (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => w794293 hS hind (w365541 j b)
  refine ⟨fun b => ⟨w968506 (hx b) (by omega), w968506 (hxi b) (by omega)⟩,
    fun i b => w968506 (w775088 i b) (by omega),
    fun l => ⟨w968506 (hu1 l) (by omega), w968506 (hui l) (by omega)⟩,
    fun I I' => ⟨w968506 (w083319 I) (by omega), w968506 (w809691 I) (by omega), ?_⟩,
    fun j b => ⟨w968506 (w365541 j b) (by omega),
      w968506 (w120891 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact w113298 hS hind (w968506 (w083319 I') h4) (w809691 I)

end w439130.w056610.w142954
