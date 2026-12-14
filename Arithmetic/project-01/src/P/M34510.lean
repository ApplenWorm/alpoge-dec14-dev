module
public import P.M75717
import P.M87662
import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem w307882 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (w951798 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem w002415 {σ : Type} (b : ℕ) : v992012 b (1 : MvPolynomial σ ℤ) := by
  have h := (w951798 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem w983349 {b : ℕ} (hb : 3 ≤ b) :
    v992012 b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, v992012 1 (X i : MvPolynomial (Fin 3) ℤ) := (w951798 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (w951798 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (w951798 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (w951798 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem w007505 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open w801425 in
private theorem w595062 {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (w387345 : Function.Injective (v ∘ e) → Algebra.FormallySmooth (w978860 (v ∘ e)) (w778813 v e t) →
      Algebra.Smooth (w116803 N (v ∘ e)) (w826027 v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have w686179 : (w220883 v e t a.natAbs).Etale := (w685362 v e t I hI a ha hu).1 het
  have hinj := w727479 v e t a.natAbs w686179
  have w088411 : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := w992959 v e t a.natAbs w686179 hinj
  have := w387345 w088411 inferInstance
  have hU := w142116 v e t N
  have w553300 : Algebra.Etale (w116803 N (v ∘ e)) (w826027 v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : w220883 v e t N = (algebraMap (w116803 N (v ∘ e)) (w826027 v e t N)).comp (w511740 v e N) :=
    w999827 fun i => Subtype.ext (by
      change (w220883 v e t N (X i) : K) = (w511740 v e N (X i) : K)
      rw [w426519, w731971])
  have hθ : (w220883 v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (w567238 v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 w553300)
  exact (w685362 v e t I hI (N : ℤ) hN' hu).2 hθ

theorem w153655 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s B : ℕ} (hP : w340785 P s) (hsB : s ≤ B) (w926297 : w131898 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.v185394 ℤ)
    (hW : ∀ f, aeval P.w763552 (W f) = c * algebraMap (w034115 g) (w951984 g) (w725268 M f))
    (w703229 : ∀ f, v992012 B (W f)) (D : (Fin g → w935068 g M) → MvPolynomial P.v185394 ℤ)
    (hD : ∀ E, aeval P.w763552 (D E) = c * algebraMap (w034115 g) (w951984 g) (w829896 M E))
    (w826361 : ∀ E, v992012 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.v185394 ℤ)
    (hch : ∀ k, ∃ n : (w935068 g 2 → w935068 g M) → ℤ, (∀ σ, n σ ≠ 0 → w908040 σ) ∧
      aeval P.w763552 (ch k) = algebraMap (w034115 g) (w951984 g) (w692956 M n))
    (w437142 : ∀ k, v992012 B (ch k))
    (w380926 : ∀ f, (W f).IsWeightedHomogeneous P.v668546 (w277345 g))
    (w706330 : ∀ E, (D E).IsWeightedHomogeneous P.v668546 (g + 2))
    (w967557 : ∀ k, (ch k).IsWeightedHomogeneous P.v668546 (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : w594081 g => algebraMap P.v687809
      (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.v714870 (X (Sum.inl (f i)))) : MvPolynomial (w594081 g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have w890316 : v074912.v801307 G := hT.1.1.2.1
  have hSA : w597466 G := hT.2.2.2.2.2.1
  let v : P.v185394 → w660187 g := fun l => w415910 g (P.w763552 l)
  have hI : ∀ p, p ∈ P.v714870 ↔ aeval v p = 0 := by
    intro p
    rw [P.v583550, ← w801425.w104209 (w415910 g) P.w763552 p,
      map_eq_zero_iff _ (w415910 g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.v714870 (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.v714870 (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact w007505 _
  have w595136 : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, w667821, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.w465219 w926297.2.2.2.1 w926297.2.2.2.2.1
    w926297.2.2.2.2.2.2.2.1 hc W w380926 hW D w706330 hD ch w967557 hch
  refine w595062 v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.v714870 hI hu a ha (het k f E)
    N w595136 fun hinj w596599 => ?_
  obtain ⟨τ, _, y, hy, w977455⟩ := hP.sized
  let w725258 : w198150 := { K := w660187 g, τ := τ, y := y, indep := hy }
  have w489823 : B < G B := w331226 hG B
  have w633919 : G B ≤ G (G B) := hG.1 w489823.le
  have h4 : 4 ≤ G B := w307882 hG B
  have hcard : card P.v185394 ≤ s := by
    have := w977455.2.1
    rw [card_sum] at this
    omega
  have w107972 : ∀ l, w854558 B y (v l) := fun l => w968506 hsB (w977455.2.2 (Sum.inl l))
  have w365541 : ∀ F : MvPolynomial P.v185394 ℤ, v992012 B F → w854558 (G B) y (aeval v F) := fun F hF =>
    (w890316 w725258 B P.v185394).1 v (aeval v F) w107972 ⟨F, 1, hF, w002415 B, by simp, by simp⟩
  have hinv : w854558 (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (w890316 w725258 (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, w002415 _, w983349 (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [w365541 _ (w437142 k), w365541 _ (w826361 E), w365541 _ (w703229 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA w725258 (G (G B)) (w594081 g) (Option P.v185394) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ w596599 N w595136 hN
  · exact le_trans w977455.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact w968506 (by omega) (w107972 _)
  · exact le_trans w977455.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact w968506 (by omega) (w107972 l)

end w439130.w611278.w808686
