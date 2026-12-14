import P.M77920
import P.M94952
import P.M69859
import P.M73855
import P.M27904
import P.M37638
import P.M80050

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

open CategoryTheory AlgebraicGeometry in
theorem w954979 {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ w632472 A e} (t : w062698 A Ω j)
    (hε : ∀ t, e (ε t) = ex t) : ∃ (M : w870640) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _),
      w269095 A X π ∧ X.Ω = Ω ∧ ∀ a, w300491.map A e rfl (π a) = j (v382633 a) := by
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := v790910.w300491.map A (i := algebraMap K w340002) e rfl
  have inj : Function.Injective io := v790910.w350878 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : w632472 A e} (q : n • y = 0) : ∃ P, io P = y :=
    v790910.w996960 (v790910.w491231 v490912) rfl z q
  have tor : ∀ {n} {a : w811617 (Fin g)}, n • a ∈ w829584 _ → (m * n) • j (v382633 a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (w871522.2 ha)
  choose π₀ hπ using fun a : w811617 (Fin g) => show ∃ y, io y = j (w598374 g a) by
    obtain ⟨n, n0, hn⟩ := w663529.w876982 a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : w811617 (Fin g) →+ v790910.w207321 A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (v382633 a) := hπ
  have fx (σ : w217432.v050344 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : w217432.v050344 (e '' K) →* Module.End ℤ (w632472 A e) :=
    { toFun σ := (w391106 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 (RingHom.id ℂ) ≫ P.v207258 = _
        simp [v790910.w756521])
      map_mul' σ τ := LinearMap.ext fun P => v790910.w300491.ext (by
        change v790910.w756521 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.v207258 =
          v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 (τ.1 : ℂ →+* ℂ) ≫ P.v207258
        simp [v790910.w756521]) }
  have w733344 (σ : w217432.v050344 (e '' K)) (ν : v419327 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := v790910.w300491.ext (by
    change v790910.w756521 (σ.1 : ℂ →+* ℂ) ≫ v790910.w756521 e ≫ _ =
      v790910.w756521 e ≫ v790910.w756521 (ν.1 : w340002 →+* w340002) ≫ _
    rw [← Category.assoc, ← Category.assoc, v790910.v739701.w463656, v790910.v739701.w463656]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, w457948, lc, hΦ⟩ := J.w950745.v714144 (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.w069986 _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := v790910.w253155 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := w488465 e (fx σ)
      rw [w733344 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.v650697 (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((w457948.ex r).trans (hε r).symm)
  have w670872 (γ : v419327 M) (σ : v419327 K) (q : σ.1 = γ.1) (a a' : w811617 (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := w944604 e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, w733344 _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := w658526 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.w292961 w457948 c0 lc ⟨max m' (max m 2), ?_⟩, w457948⟩, π, ⟨le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, w670872, j, t, hπ⟩, rfl, hπ⟩
  · rintro γ ⟨l, _, ι, l1, w079641⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine w670872 γ (v163401 le γ) rfl a a (v790910.w300491.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ w079641 (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg v790910.w300491.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact w959501.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, w314287, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.w069986 (io y)
    obtain ⟨a, rfl⟩ := w084821 w314287.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

theorem w996971 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : Fin g ⊕ Fin g → ℤ) :
    w443008 Ω (w502884 (a ∘ Sum.inl, a ∘ Sum.inr)) = fromCols Ω 1 *ᵥ fun j => (a j : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, w242173.K.w443008]
  congr 2 <;> exact funext fun i => Complex.ofReal_intCast _

theorem w235966 {σ : K →+* ℂ} {U} {t : Fin g → _} {u : _ →+ w300491 A σ} {Ω N : Matrix (Fin g) (Fin g) ℂ}
    {m : ℕ} (d : v790910.dim A = g) (x : w236420 (U := U) t u) (s : w421579 Ω) (w314287 : N.det ≠ 0) (m0 : m ≠ 0)
    (k : ∀ z, u (N *ᵥ z) = 0 → ∃ a : _ ⊕ Fin g → ℤ, z = fromCols Ω 1 *ᵥ fun j => (a j : ℂ))
    (k' : ∀ a : _ ⊕ Fin g → ℤ, m • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (a j : ℂ)) = 0) :
    ∃ (e ε : _) (M : w870640) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), w269095 A X π ∧ X.Ω = Ω ∧
      e.comp (algebraMap K w340002) = σ ∧ ∀ a ∈ w123946.w829584 _, π (m • a) = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e : w340002 →+* ℂ, e.comp (algebraMap K w340002) = σ := by
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K w340002 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let _ := σ.toAlgebra
    exact ⟨(IsAlgClosed.lift : w340002 →ₐ[K] ℂ).toRingHom,
      RingHom.ext (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).commutes⟩
  choose ε hε using fun t : ℚ => w730007 e (x := ex t)
    (let _ := e.toAlgebra; (w561525.w683075 t).tower_top w340002)
  obtain ⟨P, hP⟩ := s.w867373
  let j : V (Fin g) →+ w632472 A e :=
    (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj : ∀ a, j a = u (N *ᵥ w443008 Ω a) := fun a => by rw [← hP]; rfl
  have k₂ : ∀ l ∈ w433119 g, j (m • l) = 0 := fun l hl => by
    obtain ⟨a, rfl⟩ := w118873.1 hl
    rw [map_nsmul, hj, ← k' (Sum.elim a.1 a.2), ← w996971]
    rfl
  obtain ⟨M, i, X, π, b, c, h⟩ := w954979 (j := j) ⟨d, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := k _ ((hj a).symm.trans z)
    rw [← w996971, ← hP] at q
    exact P.injective q ▸ AddSubgroup.subset_closure ⟨_, rfl⟩, m, m0, k₂⟩, U, t, u, N, x, w314287, hj⟩ hε
  refine ⟨e, ε, M, i, X, π, b, c, rfl, fun a z => v790910.w350878 A e rfl ?_⟩
  rw [map_zero, map_nsmul, map_nsmul, h, ← map_nsmul, k₂ _ (w959501.2 z)]

end w357067.w664428

end
