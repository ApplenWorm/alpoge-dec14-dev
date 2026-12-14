module
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w047818
open MvPolynomial

variable (S : w192698) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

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

private theorem w321208 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.v294081 L} {x}
    (h : P.v753664 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := w473788.v294081.v753664.w317189 h (w473788.v294081.w627354 P)
  rw [hx, w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem w075495 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem w401321 (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem w998195 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem w836348 {P : S.G.v294081 K} {H : AddSubgroup (S.G.v294081 S.E)} (h : S.w213036 P = H) :
    S.w885065 P = H := by
  ext b
  rw [S.w594019 P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.v294081 S.E) ∈ S.w213036 P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem w712243 {Z : S.G.v294081 K₀} {p : S.G.v294081 S.E} {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (w512847 : Z.v753664 ζ) (hp : p.v753664 x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.w440010 S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [w401321]
  exact (w473788.v294081.w486827 (E := S.E) w512847 hp hζ hx).1 h F hF

theorem w792298 {Z : S.G.v294081 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (w512847 : Z.v753664 ζ)
    (hζ : ζ o = 1) {p : S.G.v294081 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.v753664 x) (hx : x o = 1)
    (w253622 : Z.w440010 S.E p) : ∃ J : AddSubgroup (S.G.v294081 K₀ × S.G.v294081 S.E),
      (∀ (Q : S.G.v294081 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.v753664 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.v294081 S.E, q.v753664 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.v753664 (fun l => aeval ζ (a l)) ∧ q.v753664 fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.w440010 S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have w536362 : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have w441061 : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← w536362, hF]; rfl
    rw [← w401321]
    exact w712243 S w512847 hp hζ hx w253622 h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) w441061).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) w441061
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, w513829, -⟩ := S.w255103 (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.v753664 (fun l => aeval ζ (a l)) ∧ q.v753664 fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (w513829 Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b w055743 w713276
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := w473788.v294081.v753664.v754373 S.homogeneous hQ i
      rw [w998195] at h0
      have h1 := w712243 S w512847 hp hζ hx w253622 h0
      rw [w401321, ← w998195] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.v294081 S.E, q.v753664 fun l => eval x (a l) :=
      w473788.v294081.w345183 S.homogeneous heq ⟨b, w055743, w713276⟩
    refine ⟨q, hq, (w513829 Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold w473788.v294081.w440010
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [w321208 hQ hF] at h0
    rw [w321208 hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := w712243 S w512847 hp hζ hx w253622 h1
    rw [w401321, aeval_bind₁] at h2
    exact h2

theorem w956022 {q : S.G.v294081 S.E} (h : (0 : S.G.v294081 K₀).w440010 S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.v294081 S.E).1.rep
  have h0 : (0 : S.G.v294081 K₀).v753664 fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (w473788.v294081.w627354 (0 : S.G.v294081 S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.v294081 S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.v294081 K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [w321208 h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.v753664 (c • e0) := by rw [← hq]; exact w473788.v294081.w627354 q
  exact w473788.v294081.v753664.ext hq' ((w473788.v294081.w627354 (0 : S.G.v294081 S.E)).smul hc)

theorem w356669 {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.v294081 K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.v753664 fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, w573381, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu w573381
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := w573381
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.v753664 fun l => aeval ζ (c l) := by
    have h1 := (w473788.v294081.w627354 Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => w810767 (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem w499149 {Z : S.G.v294081 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (w512847 : Z.v753664 ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.w213036 Z, ∃ x, p.v753664 x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have w005232 : S.w785189 (S.w213036 Z) Z := (S.w223748 Z Z).2 (by intro q e hq h0; exact h0)
  have w983376 : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have w307406 : ∀ p ∈ S.w213036 Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.v753664 ((p.1.rep o)⁻¹ • p.1.rep) := (w473788.v294081.w627354 p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [w321208 hx w983376, map_mul, ← w401321 S _ F, h1, mul_zero]
  have h1 := w005232 (X o * F) _ w983376 w307406
  rw [w321208 w512847 w983376, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem w117746 {Z : S.G.v294081 K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (w512847 : Z.v753664 ζ)
    (hζ : ζ o = 1) {p : S.G.v294081 S.E} {x : Fin (S.r + 1) → S.E} (hp : p.v753664 x) (hx : x o = 1)
    (w253622 : Z.w440010 S.E p) (c : S.G.v294081 S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).v753664 (fun l => aeval ζ (w l)) ∧ (p + c).v753664 fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.v294081 S.E).1.rep
  have hy : (-c : S.G.v294081 S.E).v753664 y := w473788.v294081.w627354 _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have w000881 : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have w990265 : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, w990265]
  have w436164 : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [w401321, w000881]) <;> rfl
  have hc' : (S.const K₀ (-c)).v753664 fun m => algebraMap S.E K₀ (y m) :=
    S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have w713276 : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← w000881] at h0
    exact hjl (by rw [← w436164]; exact w712243 S w512847 hp hζ hx w253622 h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).v753664 fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ w512847 hc' j l₀ w713276
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact w000881 ζ l
  · have h1 : (p - -c).v753664 fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact w436164 l

theorem w754382 {Z Ψ : S.G.v294081 K₀} {ζ : Fin (S.r + 1) → K₀} (w512847 : Z.v753664 ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).v753664 fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.v753664 fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).v753664 fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).v753664 fun l => f (ζ l) :=
    S.G.w508735 S.homogeneous (f.restrictScalars S.k) w512847
  obtain ⟨u, hu, hfu⟩ := w473788.v294081.v753664.w317189 hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).v753664 fun l => f (aeval ζ (a l)) :=
    S.G.w508735 S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← w075495 f ζ (a l), hfu, w465852 (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end w387988.w430892.w047818
