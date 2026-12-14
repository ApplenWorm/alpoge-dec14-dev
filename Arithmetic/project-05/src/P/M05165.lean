module
public import P.M32514
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.TensorProduct.Nontrivial

@[expose] public section

noncomputable section
namespace w387988.w430892.w121596
open MvPolynomial w439130.w408040 TensorProduct

variable (S : w192698) {m : ℕ} {ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k}

private theorem w465852 {R T τ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype τ] {p : MvPolynomial τ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : τ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w702970 {r : ℕ} {L : Type} [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) :
    ∃ o, x o ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

private theorem w371730 {r : ℕ} {Λ : Fin (r + 1) → Finset (Fin (r + 1))} (hΛ : ∀ b, Λ b = ∅) {L : Type}
    [Field L] {x : Fin (r + 1) → L} (hx : x ≠ 0) : w728480 Λ x := by
  obtain ⟨o, ho⟩ := w702970 hx
  exact ⟨o, hΛ o, ho⟩

private theorem w672966 {τ κ : Type} [Finite τ] {σ : κ → MvPolynomial τ S.k}
    {q : MvPolynomial τ S.k} (hq : ∀ y : τ → S.E, (∀ i, aeval y (σ i) = 0) → aeval y q = 0)
    {L : Type} [Field L] [Algebra S.k L] {x : τ → L} (hx : ∀ i, aeval x (σ i) = 0) : aeval x q = 0 := by
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Nontrivial (L ⊗[S.k] S.E) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain S.k L S.E
    (algebraMap S.k L).injective (algebraMap S.k S.E).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (L ⊗[S.k] S.E)
  letI : Field (L ⊗[S.k] S.E ⧸ M) := Ideal.Quotient.field M
  let φ : L →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeLeft
  let ψ : S.E →ₐ[S.k] L ⊗[S.k] S.E ⧸ M := (Ideal.Quotient.mkₐ S.k M).comp Algebra.TensorProduct.includeRight
  letI : Algebra S.E (L ⊗[S.k] S.E ⧸ M) := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E (L ⊗[S.k] S.E ⧸ M) :=
    IsScalarTower.of_algebraMap_eq fun a => (ψ.commutes a).symm
  have hφ : ∀ p : MvPolynomial τ S.k, aeval (fun t => φ (x t)) p = φ (aeval x p) := fun p => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let I : Ideal (MvPolynomial τ S.E) := Ideal.span (Set.range fun i => map (algebraMap S.k S.E) (σ i))
  have hmem : map (algebraMap S.k S.E) q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    rw [mem_vanishingIdeal_iff]
    intro y hy
    rw [mem_zeroLocus_iff] at hy
    rw [aeval_map_algebraMap]
    exact hq y fun i => by
      have := hy _ (Ideal.subset_span ⟨i, rfl⟩)
      rwa [aeval_map_algebraMap] at this
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨N, hN⟩ := hmem
  have w441061 : I ≤ RingHom.ker (aeval (fun t => φ (x t)) : MvPolynomial τ S.E →ₐ[S.E] L ⊗[S.k] S.E ⧸ M) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [aeval_map_algebraMap, hφ, hx i, map_zero]
  have h := w441061 hN
  rw [RingHom.mem_ker, map_pow, aeval_map_algebraMap, hφ] at h
  exact (map_eq_zero_iff φ φ.toRingHom.injective).1 (pow_eq_zero_iff'.mp h).1

private theorem w990294 (hΛ : ∀ b, S.ω.Λ b = ∅) {f : MvPolynomial (Fin (S.r + 1)) S.k} {e : ℕ}
    (hf : f.IsHomogeneous e) (h : ∀ P : S.G.v294081 S.E, aeval P.1.rep f = 0) {y : Fin (S.r + 1) → S.E}
    (hy0 : y ≠ 0) (hy : ∀ i, aeval y (S.ρ i) = 0) : aeval y f = 0 := by
  obtain ⟨P, hP⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous hy (w371730 hΛ hy0)
  obtain ⟨u, hu, hrep⟩ := hP.w317189 (w473788.v294081.w627354 P)
  have := h P
  rw [hrep, w465852 hf, mul_eq_zero] at this
  exact this.resolve_left (pow_ne_zero _ hu)

theorem w030709 (hΛ : ∀ b, S.ω.Λ b = ∅) (w784983 : v178736 ρ₁) (w799057 : S.w431533 ρ₁) {L : Type} [Field L]
    [Algebra S.k L] {x : Fin (S.r + 1) → L} (hx : x ≠ 0) :
    (∀ i, aeval x (S.ρ i) = 0) ↔ ∀ i, aeval x (ρ₁ i) = 0 := by
  obtain ⟨o, ho⟩ := w702970 hx
  constructor
  · intro hρ i
    obtain ⟨e, he⟩ := w784983 i
    have w557215 : ∀ P : S.G.v294081 S.E, aeval P.1.rep (ρ₁ i) = 0 :=
      (w799057 (ρ₁ i) e he).2 fun j => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨i, rfl⟩⟩
    have h := w672966 S (σ := S.ρ) (q := X o * ρ₁ i) (fun y hy => by
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [map_mul, w990294 S hΛ he w557215 hy0 hy, mul_zero]) hρ
    rw [map_mul, aeval_X, mul_eq_zero] at h
    exact h.resolve_left ho
  · intro w694965 i
    obtain ⟨e, he⟩ := S.homogeneous i
    obtain ⟨N, hN⟩ := (w799057 (S.ρ i) e he).1 (fun P => P.2.1 i) o
    have w441061 : Ideal.span (Set.range ρ₁) ≤
        RingHom.ker (aeval x : MvPolynomial (Fin (S.r + 1)) S.k →ₐ[S.k] L) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      exact w694965 j
    have h := RingHom.mem_ker.1 (w441061 hN)
    rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ho)

private def w189505 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) : L :=
  ∑ l, y l * aeval x (pderiv l p)

private theorem w725330 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin (S.r + 1)) S.k) :
    w189505 S x y (∑ j ∈ s, f j) = ∑ j ∈ s, w189505 S x y (f j) := by
  simp only [w189505, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private theorem w932867 {L : Type} [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L)
    (p q : MvPolynomial (Fin (S.r + 1)) S.k) :
    w189505 S x y (p * q) = w189505 S x y p * aeval x q + aeval x p * w189505 S x y q := by
  simp only [w189505, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

theorem w943851 (w799057 : S.w431533 ρ₁) {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L}
    (h : v732650 ρ₁ x y) : v732650 S.ρ x y := by
  obtain ⟨hx0, hx⟩ := h
  obtain ⟨o, ho⟩ := w702970 hx0
  refine ⟨hx0, fun i => ?_⟩
  obtain ⟨e, he⟩ := S.homogeneous i
  obtain ⟨N, hN⟩ := (w799057 (S.ρ i) e he).1 (fun P => P.2.1 i) o
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hN
  have h0 : aeval x (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, (hx j).1, mul_zero]
  rw [map_mul, map_pow, aeval_X, mul_eq_zero] at h0
  have w401770 := h0.resolve_left (pow_ne_zero _ ho)
  refine ⟨w401770, ?_⟩
  have h1 : w189505 S x y (X o ^ N * S.ρ i) = 0 := by
    rw [← hc, w725330]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hd : w189505 S x y (ρ₁ j) = 0 := (hx j).2
    rw [w932867, (hx j).1, hd, mul_zero, mul_zero, add_zero]
  rw [w932867, w401770, mul_zero, zero_add, map_pow, aeval_X, mul_eq_zero] at h1
  exact h1.resolve_left (pow_ne_zero _ ho)

private theorem w143981 {κ : Type} (σ : κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    {F : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hF : ∀ u v : Fin (S.r + 1) → S.E, u ≠ 0 → v ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → (∀ i, aeval v (S.ρ i) = 0) →
      (∀ t, aeval (Sum.elim u v) (σ t) = 0) → aeval (Sum.elim u v) F = 0)
    {L : Type} [Field L] [Algebra S.k L] {x y : Fin (S.r + 1) → L} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (hy : ∀ i, aeval y (S.ρ i) = 0) (hσ : ∀ t, aeval (Sum.elim x y) (σ t) = 0) :
    aeval (Sum.elim x y) F = 0 := by
  obtain ⟨a, ha⟩ := w702970 hx0
  obtain ⟨b, hb⟩ := w702970 hy0
  let T : (S.ι ⊕ S.ι) ⊕ κ → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k :=
    Sum.elim (Sum.elim (fun i => rename Sum.inl (S.ρ i)) fun i => rename Sum.inr (S.ρ i)) σ
  have h := w672966 S (σ := T) (q := X (Sum.inl a) * X (Sum.inr b) * F) (x := Sum.elim x y)
    (fun z hz => by
      obtain ⟨u, v, rfl⟩ : ∃ u v, z = Sum.elim u v :=
        ⟨z ∘ Sum.inl, z ∘ Sum.inr, (Sum.elim_comp_inl_inr z).symm⟩
      have hu : ∀ i, aeval u (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inl i))
      have w573381 : ∀ i, aeval v (S.ρ i) = 0 := fun i => by
        simpa [T, aeval_rename] using hz (Sum.inl (Sum.inr i))
      have hs : ∀ t, aeval (Sum.elim u v) (σ t) = 0 := fun t => by simpa [T] using hz (Sum.inr t)
      by_cases hu0 : u = 0
      · simp [hu0]
      by_cases w961853 : v = 0
      · simp [w961853]
      rw [map_mul, hF u v hu0 w961853 hu w573381 hs, mul_zero])
    (by
      rintro ((i | i) | t)
      · simpa [T, aeval_rename] using hx i
      · simpa [T, aeval_rename] using hy i
      · simpa [T] using hσ t)
  rw [map_mul, map_mul, aeval_X, aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero ha hb)

private theorem w572035 {r : ℕ} {L : Type} [Field L] {v w : Fin (r + 1) → L} (w573381 : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ a b, v a * w b = v b * w a) : Projectivization.mk L v w573381 = Projectivization.mk L w hw := by
  obtain ⟨l, hl⟩ := w702970 hw
  refine (Projectivization.mk_eq_mk_iff' L v w w573381 hw).2 ⟨v l / w l, funext fun c => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, h l c, mul_div_assoc, div_self hl, mul_one]

private def w594519 (hΛ : ∀ b, S.ω.Λ b = ∅) (w784983 : v178736 ρ₁) (w799057 : S.w431533 ρ₁) (ω₁ : w473788 ρ₁)
    (w424689 : ∀ b, ω₁.Λ b = ∅) (L : Type) [Field L] [Algebra S.k L] : S.ω.v294081 L ≃ ω₁.v294081 L where
  toFun P := ⟨P.1, (w030709 S hΛ w784983 w799057 P.1.rep_nonzero).1 P.2.1, w371730 w424689 P.1.rep_nonzero⟩
  invFun P := ⟨P.1, (w030709 S hΛ w784983 w799057 P.1.rep_nonzero).2 P.2.1, w371730 hΛ P.1.rep_nonzero⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem w398425 (hΛ : ∀ b, S.ω.Λ b = ∅) (w784983 : v178736 ρ₁) (w799057 : S.w431533 ρ₁) {n : ℕ}
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k)
    (w451795 : ∀ (P Q : S.G.v294081 S.E) x y, P.v753664 x → Q.v753664 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).v753664 fun l => aeval (Sum.elim x y) (law j l))
    (ω₁ : w473788 ρ₁) (w424689 : ∀ b, ω₁.Λ b = ∅) (κ : Fin ω₁.g → Fin S.ω.g → S.k)
    (hκ : ∀ (L : Type) [Field L] [Algebra S.k L] (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), ω₁.w402805 o x →
      ∀ a (D : Derivation S.k L L), ω₁.v080867 a o x D = ∑ a', algebraMap S.k L (κ a a') * S.ω.v080867 a' o x D) :
    ∃ (G₁ : ω₁.w606158) (e : S.G.v294081 S.E ≃+ G₁.v294081 S.E),
      (∀ p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k → Prop, (∀ j l, p (law j l)) → ∀ j l, p (G₁.law j l)) ∧
      ∀ P x, (e P).v753664 x ↔ P.v753664 x := by
  let w855738 := w594519 S hΛ w784983 w799057 ω₁ w424689
  have w579418 : ∀ {L : Type} [Field L] [Algebra S.k L] {x : Fin (S.r + 1) → L}, x ≠ 0 →
      (∀ i, aeval x (ρ₁ i) = 0) → ∀ i, aeval x (S.ρ i) = 0 := fun hx h => (w030709 S hΛ w784983 w799057 hx).2 h
  have w290885 : ∀ {u : Fin (S.r + 1) → S.E}, u ≠ 0 → (∀ i, aeval u (S.ρ i) = 0) → ∃ P : S.G.v294081 S.E, P.v753664 u :=
    fun hu0 hu => w473788.v294081.w345183 S.homogeneous hu (w371730 hΛ hu0)
  have w346771 : ∀ {L : Type} [Field L] [Algebra S.k L] (P Q : S.G.v294081 L) (x y : Fin (S.r + 1) → L), P.v753664 x →
      Q.v753664 y → ∀ j j' a b, aeval (Sum.elim x y) (law j a * S.G.law j' b - law j b * S.G.law j' a) = 0 := by
    intro L _ _ P Q x y hx hy j j' a b
    refine w143981 S (Empty.elim : Empty → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) ?_
      hx.v915263 hy.v915263 (hx.v754373 S.homogeneous) (hy.v754373 S.homogeneous) (fun t => t.elim)
    intro u v hu0 w961853 hu w573381 _
    obtain ⟨P', hP'⟩ := w290885 hu0 hu
    obtain ⟨Q', hQ'⟩ := w290885 w961853 w573381
    simp only [map_sub, map_mul]
    by_cases hV : ∀ l, aeval (Sum.elim u v) (law j l) = 0
    · rw [hV a, hV b]; ring
    by_cases hW : ∀ l, aeval (Sum.elim u v) (S.G.law j' l) = 0
    · rw [hW a, hW b]; ring
    push Not at hV hW
    obtain ⟨l, hl⟩ := hV
    obtain ⟨l', hl'⟩ := hW
    have h1 := (w451795 P' Q' u v hP' hQ').2 j l hl
    have h2 := S.G.sound S.E P' Q' u v hP' hQ' j' l' hl'
    obtain ⟨c, -, hc⟩ := h1.w317189 h2
    have hca := congrFun hc a
    have hcb := congrFun hc b
    simp only [Pi.smul_apply, smul_eq_mul] at hca hcb
    rw [hca, hcb]
    ring
  let grp : ∀ (L : Type) [Field L] [Algebra S.k L], AddCommGroup (ω₁.v294081 L) := fun L _ _ =>
    @Equiv.addCommGroup _ _ (w855738 L).symm (S.G.group L)
  refine ⟨{ group := grp, n := n, law := law, complete := ?_, sound := ?_, invariant := ?_ },
    { toEquiv := w855738 S.E, map_add' := fun _ _ => rfl }, fun p hp j l => hp j l, fun _ _ => Iff.rfl⟩
  · intro L _ _ P Q x y hx hy
    by_contra w713276
    push Not at w713276
    have h := w143981 S (fun w560522 : Fin n × Fin (S.r + 1) => law w560522.1 w560522.2) (F := 1)
      (fun u v hu0 w961853 hu w573381 hs => by
        obtain ⟨P', hP'⟩ := w290885 hu0 hu
        obtain ⟨Q', hQ'⟩ := w290885 w961853 w573381
        obtain ⟨j, l, hjl⟩ := (w451795 P' Q' u v hP' hQ').1
        exact absurd (hs (j, l)) hjl)
      hx.v915263 hy.v915263 (w579418 hx.v915263 (hx.v754373 w784983)) (w579418 hy.v915263 (hy.v754373 w784983))
      fun w560522 => w713276 w560522.1 w560522.2
    simp at h
  · intro L _ _ P Q x y hx hy j l hjl
    have hx' : ((w855738 L).symm P).v753664 x := hx
    have hy' : ((w855738 L).symm Q).v753664 y := hy
    obtain ⟨j', l', w598857⟩ := S.G.complete L ((w855738 L).symm P) ((w855738 L).symm Q) x y hx' hy'
    have hW := S.G.sound L ((w855738 L).symm P) ((w855738 L).symm Q) x y hx' hy' j' l' w598857
    have w961853 : (fun l => aeval (Sum.elim x y) (law j l)) ≠ 0 := fun h0 => hjl (congrFun h0 l)
    refine ⟨w961853, (w572035 w961853 hW.v915263 fun a b => ?_).trans hW.2⟩
    have := w346771 _ _ x y hx' hy' j j' a b
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  · intro L _ _ P Q x y z o o' w696705 hx hy hz w224943 w529526 w774830 a D
    have w660186 : ∀ {o} {w : Fin (S.r + 1) → L}, ω₁.w402805 o w → S.ω.w402805 o w := fun {o w} h =>
      ⟨hΛ o, h.2.1, w579418 (fun h0 => zero_ne_one ((congrFun h0 o).symm.trans h.2.1)) h.2.2⟩
    have hx' : ((w855738 L).symm P).v753664 x := hx
    have hy' : ((w855738 L).symm Q).v753664 y := hy
    have hz' : ((S.G.group L).sub ((w855738 L).symm P) ((w855738 L).symm Q)).v753664 z := hz
    rw [hκ L w696705 z w774830, hκ L o x w224943, hκ L o' y w529526, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← mul_sub, S.G.invariant L _ _ x y z o o' w696705 hx' hy' hz' (w660186 w224943) (w660186 w529526) (w660186 w774830) a' D]

end w387988.w430892.w121596
