import P.M94952
import P.M69859
import P.M73855
import P.M27904
import P.M37638
import P.M80050

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w043553 [NumberField K] (A : w589644 K) (hε : ∀ t, e (ε t) = ex t) (h : v790910.dim A = g) :
    ∃ (M : w870640) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), w269095 A X π := by
  obtain ⟨Ω, j, t⟩ := w556319 A e h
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
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.w292961 w457948 c0 lc ⟨max m' (max m 2), ?_⟩, w457948⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, w670872, j, t, hπ⟩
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

end w357067.w664428

end
