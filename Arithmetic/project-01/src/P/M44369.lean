import P.M86570
import P.M60607

namespace w595962.v240081

open w242173.K w123946 Matrix w544855

namespace v234420

section w070071

variable {g : ℕ}

noncomputable def w109303 (Ω : Matrix (Fin g) (Fin g) ℂ) : V (Fin g) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := w443008 Ω
  map_add' a b := by
    ext i
    simp only [w443008, w040329, mulVec, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' t a := by
    ext i
    simp only [w443008, w040329, mulVec, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul, Pi.add_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem w927945 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : w109303 Ω a = w443008 Ω a := rfl

theorem w719302 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) : Function.Injective (w109303 Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h1 : a.1 = 0 := by
    have hm : (Ω.map Complex.im) *ᵥ a.1 = 0 := by
      ext i
      have := congrArg Complex.im (congrFun ha i)
      simpa [w927945, w443008, w040329, mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using this
    by_contra w713276
    have := h.2.dotProduct_mulVec_pos w713276
    rw [hm, dotProduct_zero] at this
    exact lt_irrefl _ this
  have h2 : a.2 = 0 := by
    ext i
    have := congrFun ha i
    simp only [w927945, w443008, w040329, h1, Pi.add_apply, Pi.zero_apply] at this
    simpa [mulVec, dotProduct, w040329] using this
  exact Prod.ext h1 h2

theorem v596929 : Module.finrank ℝ (V (Fin g)) = Module.finrank ℝ (Fin g → ℂ) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

noncomputable def w708930 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) : V (Fin g) ≃ₗ[ℝ] (Fin g → ℂ) :=
  LinearEquiv.ofBijective (w109303 Ω) ⟨w719302 h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank v596929).1 (w719302 h)⟩

noncomputable def w694462 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) : V (Fin g) →ₗ[ℝ] V (Fin g) :=
  (w708930 h).symm.toLinearMap ∘ₗ (Complex.I • LinearMap.id) ∘ₗ (w708930 h).toLinearMap

theorem w235428 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (v : V (Fin g)) :
    w443008 Ω (w694462 h v) = Complex.I • w443008 Ω v := by
  have := (w708930 h).apply_symm_apply (Complex.I • w443008 Ω v)
  exact this

theorem w075145 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) {v w : V (Fin g)} (hw : w443008 Ω w = Complex.I • w443008 Ω v) :
    w = w694462 h v :=
  w719302 h (by rw [w927945, w927945, hw, w235428])

theorem w855526 : Submodule.span ℝ (Set.range (v382633 : w811617 (Fin g) → V (Fin g))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : x = ∑ i, x.1 i • v382633 ((Pi.single i 1, 0) : w811617 (Fin g)) +
      ∑ i, x.2 i • v382633 ((0, Pi.single i 1) : w811617 (Fin g)) := by
    ext j <;> simp only [v382633, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp [Pi.single_apply] <;>
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)] <;> simp
  rw [hx]
  exact add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

end w070071

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {Y : w544855 g' k' Γ}

theorem w663606 (ψ : Hom Y X) (w : V (Fin g')) : ψ.real (w694462 Y.w499241 w) = w694462 X.w499241 (ψ.real w) := by
  obtain ⟨N, hN⟩ := ψ.linear
  refine w075145 X.w499241 ?_
  rw [hN, w235428, hN, mulVec_smul]

def w324889 (φ : Hom Y X) : Submodule ℚ (w811617 (Fin g)) := ⨆ ρ : Hom X X, LinearMap.range (ρ.comp φ).w129731

theorem w392618 (φ : Hom Y X) (ρ : Hom X X) (w : V (Fin g')) :
    ρ.real (φ.real w) ∈ Submodule.span ℝ (v382633 '' (w324889 φ : Set (w811617 (Fin g)))) := by
  have key : Submodule.span ℝ (Set.range (v382633 : w811617 (Fin g') → V (Fin g'))) ≤
      (Submodule.span ℝ (v382633 '' (w324889 φ : Set (w811617 (Fin g))))).comap (ρ.real ∘ₗ φ.real) := by
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    refine Submodule.subset_span ⟨(ρ.comp φ).w129731 c, Submodule.mem_iSup_of_mem ρ ⟨c, rfl⟩, ?_⟩
    show v382633 (ρ.w129731 (φ.w129731 c)) = ρ.real (φ.real (v382633 c))
    rw [φ.w871221, ρ.w871221]
  exact key (w855526 ▸ Submodule.mem_top)

theorem w519803 (a b : w811617 (Fin g)) : v382633 (a + b) = v382633 a + v382633 b := map_add w313896 a b

theorem w487470 : v382633 (0 : w811617 (Fin g)) = 0 := map_zero w313896

theorem v646688 (φ : Hom Y X) : v520048 X.Ω (w324889 φ) := by
  intro v w573381 w hw
  rw [w075145 X.w499241 hw]
  have key : Submodule.span ℝ (v382633 '' (w324889 φ : Set (w811617 (Fin g)))) ≤
      (Submodule.span ℝ (v382633 '' (w324889 φ : Set (w811617 (Fin g))))).comap (w694462 X.w499241) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    refine Submodule.iSup_induction _ (motive := fun u : w811617 (Fin g) =>
      w694462 X.w499241 (v382633 u) ∈ Submodule.span ℝ (v382633 '' (w324889 φ : Set (w811617 (Fin g))))) hu ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      show w694462 X.w499241 (v382633 (ρ.w129731 (φ.w129731 c))) ∈ _
      rw [← ρ.w871221, ← φ.w871221, ← w663606 ρ, ← w663606 φ]
      exact w392618 φ ρ _
    · rw [w487470, map_zero]
      exact zero_mem _
    · intro x y hx hy
      rw [w519803, map_add]
      exact add_mem hx hy
  exact key w573381

theorem w319475 : v520048 X.Ω ⊥ := by
  intro v w573381 w hw
  have w961853 : v = 0 := by
    simpa [w487470] using w573381
  rw [w075145 X.w499241 hw, w961853, map_zero]
  exact zero_mem _

theorem w266409 (cut : w695760) (X : w544855 g k Γ) (a : V (Fin g)) (ν : ℕ) (g₀ : g ≠ 0)
    (w366876 : ν ≠ 0) (hs : w281528 X (.range fun ρ : Hom X X => ρ.real a)) : ν • a ∉ X.v610481 := by
  intro ha
  have ne : (⊥ : Submodule ℚ (w811617 (Fin g))) ≠ ⊤ := by
    intro h
    have h1 : ((Pi.single ⟨0, Nat.pos_of_ne_zero g₀⟩ 1, 0) : w811617 (Fin g)) ∈ (⊥ : Submodule ℚ (w811617 (Fin g))) :=
      h ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at h1
    have h2 := congrArg (fun x : w811617 (Fin g) => x.1 ⟨0, Nat.pos_of_ne_zero g₀⟩) h1
    simp at h2
  obtain ⟨r, r₀, w485201, F, F₀, hF, hz⟩ := cut g k Γ X ⊥ ν ne w366876 w319475
  refine F₀ (hs r r₀ w485201 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ 0 (zero_mem _) ?_
  rw [sub_zero, ← map_nsmul]
  exact ρ.w786240 ha

theorem w687300 (cut : w695760) (X : w544855 g k Γ) (a : V (Fin g)) (ν : ℕ) (w366876 : ν ≠ 0)
    (hs : w281528 X (.range fun ρ : Hom X X => ρ.real a)) (φ : Hom Y X) (b : V (Fin g'))
    (hb : ν • a - φ.real b ∈ X.v610481) : w324889 φ = ⊤ := by
  by_contra ne
  obtain ⟨r, r₀, w485201, F, F₀, hF, hz⟩ := cut g k Γ X (w324889 φ) ν ne w366876 (v646688 φ)
  refine F₀ (hs r r₀ w485201 F hF ?_)
  rintro _ ⟨ρ, rfl⟩
  refine hz _ _ (w392618 φ ρ b) ?_
  rw [← map_nsmul, ← map_sub]
  exact ρ.w786240 hb

def w221837 (X : w544855 g k Γ) (σ : Γ) (p : ℕ) (x : w811617 (Fin g)) : Prop :=
  ∃ s : ℕ, p ^ s • (X.action σ (x : w811617 (Fin g) ⧸ X.lattice) - (x : w811617 (Fin g) ⧸ X.lattice)) = 0

theorem w142422 {σ : Γ} {p : ℕ} {x y : w811617 (Fin g)} (hx : w221837 X σ p x) (hy : w221837 X σ p y) :
    w221837 X σ p (x + y) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s + t, ?_⟩
  have e₁ : ∀ z : w811617 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ s • p ^ t • z := fun z => by rw [pow_add, mul_smul]
  have e₂ : ∀ z : w811617 (Fin g) ⧸ X.lattice, p ^ (s + t) • z = p ^ t • p ^ s • z := fun z => by
    rw [pow_add, mul_comm, mul_smul]
  rw [QuotientAddGroup.mk_add, map_add, add_sub_add_comm, smul_add, e₂, hs, e₁, ht, smul_zero, smul_zero, add_zero]

theorem w581558 {σ : Γ} {p : ℕ} (hp : p.Prime) (hY : Y.w644599 σ p) (ψ : Hom Y X) (c : w811617 (Fin g')) :
    w221837 X σ p (ψ.w129731 c) := by
  obtain ⟨m₁, w145494, hm₁⟩ := w663529.w876982 c
  have hm : (k' * m₁) • c ∈ Y.lattice := by
    rw [mul_smul]
    exact Y.exponent _ hm₁
  obtain ⟨s, m', hm', w835561⟩ := Nat.exists_eq_pow_mul_and_not_dvd (mul_ne_zero Y.ne_zero w145494) p hp.one_lt.ne'
  have w073250 : Nat.Coprime (p ^ s) m' := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hm')
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 w073250
  have w677183 : ((k' * m₁ : ℕ) : ℤ) • c ∈ Y.lattice := by rw [natCast_zsmul]; exact hm
  have hc : c = (u * (p ^ s : ℕ) : ℤ) • c + (v * m' : ℤ) • c := by rw [← add_smul, huv, one_smul]
  have h1 : ((m' • ((u * (p ^ s : ℕ) : ℤ) • c) : w811617 (Fin g')) : w811617 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : ((m' : ℤ) * (u * (p ^ s : ℕ))) = u * ((k' * m₁ : ℕ) : ℤ) := by rw [w835561]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem w677183 u
  have w383868 := ψ.action σ _ _ (hY m' _ hm' (by rw [← QuotientAddGroup.mk_nsmul]; exact h1))
  have h2 : (((p ^ s) • ((v * m' : ℤ) • c) : w811617 (Fin g')) : w811617 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, ← natCast_zsmul, smul_smul]
    have : (((p ^ s : ℕ) : ℤ) * (v * m')) = v * ((k' * m₁ : ℕ) : ℤ) := by rw [w835561]; push_cast; ring
    rw [this, ← smul_smul]
    exact Y.lattice.zsmul_mem w677183 v
  obtain ⟨c', hc'⟩ := QuotientAddGroup.mk_surjective (Y.action σ ((v * m' : ℤ) • c : w811617 (Fin g')))
  have w777069 := ψ.action σ _ _ hc'.symm
  have h3 : ((p ^ s • (c' - (v * m' : ℤ) • c) : w811617 (Fin g')) : w811617 (Fin g') ⧸ Y.lattice) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, hc', ← map_nsmul,
      ← QuotientAddGroup.mk_nsmul, h2, map_zero, zero_sub, neg_eq_zero]
  refine ⟨s, ?_⟩
  have h4 := (QuotientAddGroup.eq_zero_iff _).2 (ψ.lattice _ ((QuotientAddGroup.eq_zero_iff _).1 h3))
  rw [map_nsmul, map_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub] at h4
  conv_lhs => rw [hc, map_add, QuotientAddGroup.mk_add, map_add, w383868, w777069]
  rw [add_sub_add_left_eq_sub]
  exact h4

theorem w352677 {φ : Hom Y X} (htop : w324889 φ = ⊤) {σ : Γ} {p : ℕ} (hp : p.Prime)
    (hY : Y.w644599 σ p) : X.w644599 σ p := by
  intro n y hn hy
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx : x ∈ w324889 φ := htop ▸ Submodule.mem_top
  obtain ⟨s, hs⟩ : w221837 X σ p x := by
    refine Submodule.iSup_induction _ (motive := w221837 X σ p) hx ?_ ?_ ?_
    · rintro ρ _ ⟨c, rfl⟩
      exact w581558 hp hY (ρ.comp φ) c
    · exact ⟨0, by simp⟩
    · intro x y hx hy
      exact w142422 hx hy
  have hn' : n • (X.action σ (x : w811617 (Fin g) ⧸ X.lattice) - (x : w811617 (Fin g) ⧸ X.lattice)) = 0 := by
    rw [smul_sub, ← map_nsmul, hy, map_zero, sub_zero]
  have w073250 : Nat.Coprime (p ^ s) n := Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 hn)
  have h1 : addOrderOf (X.action σ (x : w811617 (Fin g) ⧸ X.lattice) - (x : w811617 (Fin g) ⧸ X.lattice)) ∣ 1 :=
    w073250.gcd_eq_one ▸ Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hs) (addOrderOf_dvd_of_nsmul_eq_zero hn')
  have h2 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  rw [one_smul] at h2
  exact sub_eq_zero.1 h2

end v234420

theorem w946033 : w695760 → v234420 := by
  intro cut g k Γ X a ν g₀ w366876 hs
  refine ⟨v234420.w266409 cut X a ν g₀ w366876 hs, fun g' k' Y φ b hb S hY => ?_⟩
  intro e p _ ι σ γ hp hσ hγ
  exact v234420.w352677 (v234420.w687300 cut X a ν w366876 hs φ b hb) Fact.out (hY e p ι σ γ hp hσ hγ)

end w595962.v240081
