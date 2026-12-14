import P.M32587

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893

private def v046020 {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem w600437 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (v046020 L G).coeff b = L (G.coeff b) := rfl

private theorem w133568 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (v046020 L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : v046020 L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [w600437, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : v046020 L (f + g) = v046020 L f + v046020 L g := by
      ext b
      simp only [w600437, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem w747165 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (v129527 R fun _ : ι => m + 1)) + w317477 p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (v129527 ℤ fun _ : ι => m + 1)) + w317477 p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [w317477, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def w244042 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : v973332 fun _ : ι => m + 1) : v129527 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (v129527 ℤ fun _ : ι => m + 1)) + w317477 p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem w688478 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : v129527 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (v129527 R fun _ : ι => m + 1)) + w317477 p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (w244042 p m a v)) G := by
  simp only [ev, w747165 (R := R), WittVector.map_coeff]
  rfl

theorem w637058 : w501832 := by
  intro w096587 w374813 p _ m B d K A ι _ _ _ _ _ Z G hB hd w800715 w494155 γ
  by_contra hγ
  obtain ⟨L, hL, w512847⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have w189426 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [w512847, Submodule.mem_bot] at this
  let f : v129527 K fun _ : ι => m + 1 := v046020 L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := w600437 L G
  have key := w096587 w374813 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply w800715
    intro w746082
    exact (mem_support_iff.mp hb) (by rw [hcoeff, w189426 _ w746082])
  · intro a ha c hc
    apply w494155 a ha c
    intro w230147
    rw [mem_support_iff, w688478, w133568, ← w688478] at hc
    exact hc (w189426 _ w230147)

end w439130.w078010
