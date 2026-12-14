import P.M18148

set_option autoImplicit false

noncomputable section

open MvPolynomial w341306

namespace w675311.w628588

section
variable {σ : v088177} {k E L A A₀ J J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] [CommRing A] [CommRing A₀] {a b p : ℕ}
  {v : A →+* E} {G' : J' → v288669 σ.N' A} {P : w689945 σ A} {γ : w915440 σ.N σ.n a E} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L}

theorem w308156 {N : ℕ} (v : A →+* E) (z : Fin N → L) (f : v288669 N A) : aeval z (map v f) = eval₂ ((algebraMap E L).comp v) z f := by
  rw [aeval_def, eval₂_map]

variable (pa : w554150 b (w910061 v G') (P.w910061 v) γ l₀ S₀ x D ω z)
include pa

theorem w275670 (inj : Function.Injective v) (β : Fin σ.q) : (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e :=
  ⟨.of_map inj (pa.hom β).1, .of_map inj (pa.hom β).2.1, fun i => ⟨map_injective _ inj ((pa.hom β).2.2 i).1, fun j => .of_map inj (((pa.hom β).2.2 i).2 j)⟩⟩

theorem w140121 [IsDomain A] [Fintype J'] (w684590 : w712523) (inj : Function.Injective v) {c : ℕ} (w942729 : w802996 c G') (φ : A →+* ℂ) (w : Fin σ.N' → ℂ)
    (on : w662836 (gen G') φ w) (f : v288669 σ.N' A) (d : ℕ) (h : f.IsHomogeneous d) (e : eval₂ ((algebraMap E L).comp v) z f = 0) : eval₂ φ w f = 0 :=
  w684590 σ.N' c A E J' v G' f inj w942729 ((pa.w630204.2 _ d (h.map _)).2 ((w308156 v z f).trans e)) ℂ φ w on

theorem w752611 (β : Fin σ.q) (i : Fin σ.r) (s : Fin σ.N) : ((x i (σ.l β i))⁻¹ • x i) s =
    eval₂ ((algebraMap E L).comp v) z (P.ψ β i s) / eval₂ ((algebraMap E L).comp v) z (P.h β) := by
  rw [← (pa.val β).2.1 i, ← eval₂_map, ← eval₂_map]
  rfl

theorem w853435 {v₀ : A₀ →+* E} {γ₀ : w915440 σ.N σ.n a A₀} (hγ : ∀ l S, map v₀ (γ₀ l S) = γ l S) (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N)
    (h : ∀ i, ((x i (σ.l β i))⁻¹ • x i) (l' i) ≠ 0) :
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) ^ a *
      ∏ i, eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (w868153 γ₀ (σ.l β i) (σ.S β i)) / ((x i (σ.l β i))⁻¹ • x i) (l' i) ^ b =
        ω ^ a * ∏ i, aeval (x i) (w868153 γ l₀ S₀) / x i (l' i) ^ b := by
  have w490815 : (aeval z (map v (P.u β)) / aeval z (map v (P.h β))) ^ a * _ = _ := (pa.val β).2.2.2
  have e : ∀ i, aeval ((P.w910061 v).v749107 (algebraMap E L) β z i) (w868153 γ (σ.l β i) (σ.S β i)) =
      eval₂ ((algebraMap E L).comp v₀) ((x i (σ.l β i))⁻¹ • x i) (w868153 γ₀ (σ.l β i) (σ.S β i)) := fun i => by
    rw [(pa.val β).2.1 i, w868153, w868153, ← hγ, w308156]
  rw [w308156, w308156, Finset.prod_congr rfl fun i _ => e i] at w490815
  rw [Finset.prod_div_distrib, ← mul_div_assoc, w490815, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_div, ← mul_pow, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (inv_eq_zero.not.1 (left_ne_zero_of_mul (h i)))]

end

theorem v926054 {k E : Type} [Field k] [Field E] [Algebra k E] {m : ℕ} {y : Fin m → E} {A₀ A : Subalgebra k E} (g : A₀ = Algebra.adjoin k (Set.range y))
    {y₁ : Fin m → A} (hy : ∀ i, (y₁ i : E) = y i) : ∃ ι : A₀ →+* A, (A.val : A →+* E).comp ι = A₀.val ∧ ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F := by
  have le : A₀ ≤ A := g.le.trans (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; rw [← hy i]; exact (y₁ i).2))
  refine ⟨Subalgebra.inclusion le, RingHom.ext fun _ => rfl, fun c => ?_⟩
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval k y).le (g.le c.2))
  refine ⟨F, Subtype.ext (hF.symm.trans ?_)⟩
  rw [← funext hy]
  exact (comp_aeval_apply _ A.val F).symm

theorem w493714 {k E L J : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L] {N n a r m b κ p : ℕ}
    {τ : Fin p → E} {y : Fin m → E} {G : J → v288669 N E} {γ : w915440 N n a E} {l : Fin N} {S : Fin n → Fin N} {x : Fin r → Fin N → L}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k L L} {ω : L} (w464261 : w668039 b κ τ y G γ l S x D ω) {A₀ : Subalgebra k E}
    (g : A₀ = Algebra.adjoin k (Set.range y)) (t : Fin r → L) (l' : Fin r → Fin N) (O : ValuationSubring L)
    (hc : ∀ c, (algebraMap E L).comp (A₀.val : A₀ →+* E) c ∈ O) (hx : ∀ i, (t i • x i) (l' i) ≠ 0 ∧ ∀ q, (t i • x i) q / (t i • x i) (l' i) ∈ O) :
    ω ^ a * ∏ i, aeval (x i) (w868153 γ l S) / x i (l' i) ^ b ∈ O := by
  refine w464261.int O l' (fun c => ?_) (fun i => hc ⟨y i, g.ge (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) fun i => ⟨right_ne_zero_of_mul (hx i).1, fun s => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k E L]
    exact hc (algebraMap k A₀ c)
  · rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul (hx i).1)]
    exact (hx i).2 s

end w675311.w628588
