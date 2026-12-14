module
public import P.M82260
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w404762
open MvPolynomial w473788

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w390175 (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.v294081 K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (w704338 : P.v753664 ξ) (w938824 : ξ o = 1) {s : S.G.v294081 S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.v753664 x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).v753664 y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have w990943 : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [w938824])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, w513829, hc⟩ := S.w255103 A.val Subtype.val_injective φ
  let w714578 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have w564164 : (fun l => φ (w714578 l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (w513829 P p).2 ⟨w714578, w704338, by rw [w564164]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.w508735 S.homogeneous _ (v294081.w627354 s)).ext (by simpa using v294081.w627354 s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, w922698, hz2⟩ := (w513829 _ _).1 hs
  have w597884 : (P + S.const K s).v753664 fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.w508735 S.homogeneous (τ.restrictScalars S.k) w704338
  obtain ⟨u, hu, hzu⟩ := w597884.w317189 w922698
  obtain ⟨v, w573381, w525928⟩ := hy.w317189 hz2
  have w035608 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have w843468 : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [w035608]; exact (map_ne_zero τ).2 w990943
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← w035608, ← w035608, div_eq_div_iff w843468 w990943] at hab
    rw [hab]
  obtain ⟨a', w023411, ha'⟩ := w810767 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', w135539, hb'⟩ := w810767 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have w374999 : τ (ξ o) = 1 := by rw [w938824, map_one]
  have hA : aeval w714578 a' * aeval z b' - aeval z a' * aeval w714578 b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have w892859 : (fun l => A.val (w714578 l)) = ξ := rfl
    rw [w892859, hzu, w465852 w135539, w465852 w023411,
      ha' K ξ w938824, hb' K ξ w938824, ha' K _ w374999, hb' K _ w374999]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, w564164, w525928, w465852 w135539,
    w465852 w023411, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have w974297 : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ w573381
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ w974297
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end w387988.w430892.w404762
