import P.M94907
import P.M32514
import P.M56503
import P.M88644
import P.M35996

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892 w439130.V.w618655

namespace w838756

theorem w465852 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w321208 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.v294081 L}
    {x : Fin (r + 1) → L} (h : P.v753664 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 h (w473788.v294081.w627354 P)
  rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

theorem w587752 {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : v686540 g θ p) : v686540 g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, w586498 h hq, rfl⟩

theorem w281304 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} {G : ω.w606158} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.w984725 g θ) :
    G.w984725 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, w586498 h hq, e⟩

theorem v190449 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) : g ≤ G g := (w513829.1.v269580 g).le

theorem w795937 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (v383889.lift (i := 0) w513829).le (i := 2) le_rfl (by norm_num)

theorem w074352 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := w513829.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (v383889.lift (i := 0) w513829).le (hG.v073861 (hG.v707039 h1 h2)) (by norm_num)

theorem w546054 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := w513829.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.v073861 (hG.v707039 h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (v383889.lift (i := 0) w513829).le (hG.v904578 h4 h3) (by norm_num)

variable {K : w186652} {A : w864268 K} {r : ℕ} {c : A.w874488 (r + 1)}

theorem v028541 (w290048 : w351732) (presentation : v897773) (w634787 : w698173)
    {G : ℕ → ℕ} (resize : w582226 G) [NumberField K] {g : ℕ} {θ : K} (hc : c.w534570 g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : w473788 ρ) (G₁ : ω.w606158)
      (f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G₁.v294081 v864631) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), v178736 ρ ∧ ω.v862333 ∧ ω.v556251 ∧
      (∀ b, ω.Λ b = ∅) ∧ w605312 (G g) θ ρ ω ∧ G₁.w984725 g θ ∧ ω.v079265 o ζ ∧
      ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x := by
  obtain ⟨hadj, w647923, m, n, ρ, law, hsize, hρ, w691115, w644788, w451795, w799057⟩ := hc
  obtain ⟨n₀, ρ₀, w644953, G₀, f₀, w150613, w509083, w824696, w833291, hf₀⟩ :=
    w827606.w398425 w290048 presentation c
  have hirr := w743285.w539528 w634787 w150613 w833291 hf₀
  obtain ⟨L, _, _, o, ζ, w301403, w939983, w449560, hζ⟩ := w743285.w278811 (E := v864631) w150613 hirr
  have hgen : w644953.v079265 o ζ := w743285.w994200 w150613 w833291 w301403 w939983 w449560
    fun q m hq => w743285.w537941 w150613 hirr w301403 hζ hq
  haveI : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : w192698 := @w192698.mk K _ _ r (Fin n₀) ρ₀ w150613 w644953 G₀ w509083 w824696 v864631 _ _ _
  have w266882 : ∀ (p : G₀.v294081 v864631) x, p.v753664 x → c.w806029 (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have w010951 : S.w431533 ρ := fun q e hq => by
    rw [← w799057 q e hq]
    constructor
    · intro h P y hy
      exact (w321208 ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (w266882 p _ (w473788.v294081.w627354 p))
  have w947525 : ∀ (P Q : S.G.v294081 S.E) x y, P.v753664 x → Q.v753664 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).v753664 fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := w451795 _ _ x y (Set.subset_univ _) (Set.subset_univ _) (w266882 P x hP) (w266882 Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, w295892, w768063, w424689, w270241, w347095, w111328, he⟩ :=
    resize S w833291 L o ζ hgen g m n θ ρ law hadj w647923 hsize hρ w010951 w691115 w644788 w947525
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, w295892, w768063, w424689, w270241, w347095,
    w111328, fun P x => (he _ x).trans (hf₀ P x)⟩

end w838756

end w630365
