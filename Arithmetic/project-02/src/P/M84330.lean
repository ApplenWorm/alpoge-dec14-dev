module
public import P.M10593
public import P.M05425

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698.w382609
open NumberField MvPolynomial w473788
variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem w120936 {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← w883088.w075495, aeval_map_algebraMap, e]

theorem w255103 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.v294081 K × S.G.v294081 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.v753664 (fun l => i (z l)) ∧ p.v753664 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.v294081 K × S.G.v294081 L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.v753664 (fun l => i (z l)) ∧ x.2.v753664 fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (v294081.w627354 c)
      simpa [w192698.const, AlgHom.commutes] using this
    · have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (v294081.w627354 c)
      simpa [w192698.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, w662433, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have w713276 : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← w120936]
      intro h0
      apply hjl
      rw [← w120936, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz w662433 j l w713276
      simp only [← w120936] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← w120936] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem w128534 {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) :
    ∃ J : AddSubgroup (S.G.v294081 K × S.G.v294081 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.w440010 S.E q := by
  obtain ⟨b, ξ, x, w704338, hpx, -, -, hs⟩ := h.w196662 S.homogeneous
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, w513829, hc⟩ := w255103 S A.val Subtype.val_injective φ
  refine ⟨J, (w513829 P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, w704338, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (w513829 Q q).1 hQ
    exact v294081.w068481 A.val Subtype.val_injective φ z h1 h2

theorem w743429 {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) (n : ℤ) :
    (n • P).w440010 S.E (n • p) := by
  obtain ⟨J, hP, -, w513829⟩ := w128534 S h
  exact w513829 _ _ (J.zsmul_mem hP n)

theorem w130611 {P : S.G.v294081 K} {p : S.G.v294081 L} (h : P.w440010 S.E p) (c : S.G.v294081 S.E) :
    (P + S.const K c).w440010 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, w513829⟩ := w128534 S h
  exact w513829 _ _ (J.add_mem hP (hc c))

private theorem w184456 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.v294081 M}
    {x y : Fin (S.r + 1) → M} (hx : P.v753664 x) (hy : P.v753664 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.w317189 hy
  rw [w883088.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem w223748 (P : S.G.v294081 K) (δ : S.G.v294081 L) :
    S.w785189 (S.w213036 P) δ ↔ P.w440010 S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun w849476 q e hq w307406 => w849476 q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := v294081.w940428 S.homogeneous P
  rw [w184456 S (v294081.w627354 P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := v294081.w345183 S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.w440010 S.E p :=
      (v294081.w486827 hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (w184456 S (v294081.w627354 p) hp hq).1 (w307406 p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem w057218 (P : S.G.v294081 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.v294081 K₀),
    S.v129616 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := v294081.w940428 S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let w545084 : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have w868186 : S.ω.w402805 o w545084 := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := w883088.w075495 (K₀.val.restrictScalars S.k) w545084 (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := v294081.w345183 (ω := S.ω) S.homogeneous w868186.2.2 ⟨o, ho.1, by rw [w868186.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, w545084, w868186, hP₀, ?_⟩, v294081.v753664.ext (S.G.w508735 S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem v129616.w477668 {P : S.G.v294081 K} (h : S.v129616 P) {ξ : Fin (S.r + 1) → K} (hξ : P.v753664 ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, w052094⟩ := hξ.w317189 hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun w052094 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [w052094, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem w052213 (f : K →ₐ[S.E] L) (P : S.G.v294081 K) :
    S.w213036 (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.w213036 P := by
  have h1 : P.w440010 S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    v294081.w068481 (AlgHom.id S.E K) Function.injective_id f P.1.rep (v294081.w627354 P)
      (S.G.w508735 S.homogeneous _ (v294081.w627354 P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).w440010 S.E P :=
    v294081.w068481 f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.w508735 S.homogeneous _ (v294081.w627354 P)) (v294081.w627354 P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem v129616.v970391 {P : S.G.v294081 K} (h : S.v129616 P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.w508735 S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.w508735 S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.w317189 h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have w700422 : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact w700422 l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem v129616.w026673 {P : S.G.v294081 K} (h : S.v129616 P) {Q : S.G.v294081 L} (hPQ : P.w440010 S.E Q)
    (hQP : Q.w440010 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.v915263 (v294081.w627354 Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have w611094 : Q.v753664 y := (v294081.w627354 Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (v294081.w486827 hξ w611094 ho.2.1 hyo).1 hPQ
  have h2 := (v294081.w486827 w611094 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have w062960 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (w883088.w075495 T.val gen q))
    rw [w062960, ← w883088.w075495] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [w062960]
    exact Subtype.ext ((w883088.w075495 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, v294081.v753664.ext (S.G.w508735 S.homogeneous _ hξ) ?_⟩
  convert w611094 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end w387988.w430892.w192698.w382609
