module
public import P.M69832
public import P.M54617
import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w665110 {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem w196335 {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB w475126 using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA w130131 using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [w130131, w475126])
      right_inv := fun b => h₂ (by rw [w475126, w130131])
      map_mul' := fun a b => h₂ (by rw [w475126, map_mul, map_mul, w475126, w475126])
      map_add' := fun a b => h₂ (by rw [w475126, map_add, map_add, w475126, w475126]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact w665110 e f fun a => Subtype.ext (w475126 a).symm

private theorem w867289 {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem w354671 (T : w651927 g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    w415910 g (T.ρ F) = aeval (fun l => w415910 g (T.ρ (X l))) F := by
  have h : (w415910 g).comp T.ρ =
      (aeval fun l => w415910 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((w415910 g).comp T.ρ).comp C)
      ((aeval fun l => w415910 g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] w660187 g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => w415910 g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : w854558 a y x) : w854558 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (w951798 _ (Option τ) a b H H).1 h hb, he⟩

theorem w540488 {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ} {T : w651927 g M} (hL : w131898 g M)
    (hs : w284411 T s) {N : ℕ} (w595136 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    w164717 (T.w613535 N k) (w907575 (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨w080602, -⟩, -, w760422⟩ := hA
  have w890316 : v074912.v801307 G := w080602.2.1
  have hSA : w597466 G := w760422.2.2.2.1
  have w391614 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have w759487 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (w391614 b)
  have w571671 : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le w759487 hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have w833019 : G s ≤ G^[10] s := w571671 (by norm_num : 1 ≤ 10)
  have w688451 : G (G s) ≤ G^[10] s := w571671 (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((w391614 s).trans w833019)).trans hN
  have w287166 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.w849280.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have w500205 : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial w688451).trans hN
  obtain ⟨τ, _, y, hy, w887369⟩ := hs.sized
  let E : w198150 := w198150.mk (w660187 g) τ y hy
  have w285924 : E.w889322 s (w223371 T) := w887369
  have hN' : (N : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 w595136.ne'
  have w549795 : w415910 g (T.ρ (T.ch k)) ≠ 0 := T.w154615 k
  have w859501 : algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) = w415910 g (T.ρ (T.ch k)) :=
    rfl
  have w835976 := w354671 T
  have hx : ∀ l, w854558 s E.y (w415910 g (T.ρ (X l))) := fun l => w285924.2.2 (.inl l)
  have hB1 : v992012 s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (w951798 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), v992012 s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (w951798 σ σ 1 s (X i) 0).1 hs1 ((w951798 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → w660187 g :=
    fun o => o.elim (w415910 g (T.ρ (T.ch k)))⁻¹ fun l => w415910 g (T.ρ (X l))
  have w711671 : ∀ o, w854558 (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (w890316 E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.w382262.2.2.1 k, ?_, ?_⟩
      · rw [← w835976]; exact w549795
      · rw [← w835976, map_one]; exact mul_inv_cancel₀ w549795
    · exact w968506 (w759487 s) (hx l)
  have w631577 : E.w889322 (G s) w := by
    refine ⟨w285924.1.trans (w759487 s), ?_, w711671⟩
    have hc := w285924.2.1
    have := w391614 s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : w660187 g, t ∈ v108557 (w660187 g) (T.v796865 N k) ↔ t ∈ w116803 N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.w710961, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change w415910 g (T.ρ F) ∈ _
        rw [w835976]
        refine Subring.closure_mono ?_ (w867289 _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu w573381 => exact add_mem hu w573381
      | mul u v _ _ hu w573381 => exact mul_mem hu w573381
    · intro ht
      refine (Subring.closure_le (t := (v108557 (w660187 g) (T.v796865 N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : w660187 g)⁻¹ = algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch k)) *
            (algebraMap T.cone.w708171 (w660187 g) (T.v796865 N k))⁻¹ := by
          rw [T.w710961, w859501]
          field_simp
        change (N : w660187 g)⁻¹ ∈ v108557 (w660187 g) (T.v796865 N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (w415910 g (T.ρ (T.ch k)))⁻¹ = (N : w660187 g) *
              (algebraMap T.cone.w708171 (w660187 g) (T.v796865 N k))⁻¹ := by
            rw [T.w710961, w859501]
            field_simp
          change (w415910 g (T.ρ (T.ch k)))⁻¹ ∈ v108557 (w660187 g) (T.v796865 N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.w353766 (X l))
  have hsub : ∀ t, t ∈ w116803 N w → t ∈ w978860 w := fun t ht => by
    refine (Subring.closure_le (t := (w978860 w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : w660187 g)⁻¹ = algebraMap ℚ (w660187 g) (N : ℚ)⁻¹ := by simp
      change (N : w660187 g)⁻¹ ∈ w978860 w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have w743437 : ∀ t : w660187 g, t ∈ w201531 (T.w613535 N k) (w660187 g) ↔ t ∈ w978860 w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (w706277 _ _).1 ht
      have hb' : (b : w660187 g) ∈ w978860 w := hsub _ ((hI _).1 b.2)
      have hn' : (n : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (w660187 g) (n : ℚ)⁻¹ * (b : w660187 g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : w660187 g)⁻¹ * algebraMap (T.w613535 N k) (w660187 g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (w201531 (T.w613535 N k) (w660187 g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.w613535 N k)
      | algebraMap q =>
        refine (w706277 _ _).2 ⟨q.den, (q.num : T.w613535 N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu w573381 => exact add_mem hu w573381
      | mul u v _ _ hu w573381 => exact mul_mem hu w573381
  obtain ⟨w442759⟩ := T.w952974 w595136 w287166 k
  obtain ⟨P, hP, -⟩ := w442759.w917917 hM h2
  intro c
  have hc0 : w907575 (g := g) M c ≠ 0 := w558969 M c
  let z : w935068 g M → w660187 g := fun a => w907575 (g := g) M a / w907575 M c
  have w191572 : E.w889322 (G s) z := by
    refine ⟨w285924.1.trans (w759487 s), ?_, fun a => ?_⟩
    · have hc := w285924.2.1
      have := w391614 s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (w890316 E s (w935068 g M)).1 (w907575 M) _ (fun a => w285924.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change w907575 M c * (w907575 M a / w907575 M c) = _
        field_simp
  have hQ := (T.w895776 hM h2 ht w595136 w287166 k P hP).1 c
  have hQ' : Algebra.Smooth (w978860 w) (Algebra.adjoin (w978860 w) (Set.range z)) :=
    w196335 Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (w743437 u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (w743437 u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have w512847 := hSA E (G s) _ _ w z w631577 w191572 hQ'.formallySmooth N w595136.ne' w500205
  exact w196335 Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) w512847

end w439130.w611278.w808686
