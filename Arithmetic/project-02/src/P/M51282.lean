module
public import P.M82260
public import P.M84330
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w473788

namespace w272833
variable (S : w192698)

def v932501 (T : Set (S.G.v294081 S.E)) (o : Fin (S.r + 1)) (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) :
    Set (S.G.v294081 S.E) :=
  {p | p ∈ T ∧ ∃ x, p.v753664 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0}

theorem w150936 (T : Set (S.G.v294081 S.E)) (o : Fin (S.r + 1))
    (w424931 : ∀ I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E), I.IsPrime →
      (∀ q, (∀ p x, p ∈ T → p.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      (v932501 S T o I).Finite) (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) : (v932501 S T o I).Finite := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (S.r + 1)) S.E) := ⨅ (x : Fin (S.r + 1) → S.E)
    (_ : ∃ p, p ∈ T ∧ p.v753664 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have w513829 : ∀ q, q ∈ J ↔ ∀ p x, p ∈ T → p.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h p x h1 h3 h4 h5
      exact h x ⟨p, h1, h3, h4, h5⟩
    · rintro h x ⟨p, h1, h3, h4, h5⟩
      exact h p x h1 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (w513829 q).2 fun p x _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine (IH J hlt).subset ?_
    rintro p ⟨h1, x, h3, h4, h5⟩
    exact ⟨h1, x, h3, h4, fun q hq => (w513829 q).1 hq p x h1 h3 h4 h5⟩
  have w307406 : ∀ q, (∀ p x, p ∈ T → p.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I :=
    fun q h => heq ▸ (w513829 q).2 h
  by_cases htop : I = ⊤
  · subst htop
    refine Set.finite_empty.subset ?_
    rintro p ⟨-, x, -, -, hx⟩
    exact absurd (hx 1 Submodule.mem_top) (by simp)
  by_cases hprime : Ideal.IsPrime I
  · exact w424931 I hprime w307406
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine ((IH _ (hlt f hf)).union (IH _ (hlt g hg))).subset ?_
  rintro p ⟨h1, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI : I ≤ RingHom.ker (eval x) := fun q hq => RingHom.mem_ker.2 (h5 q hq)
  rcases hx with hx | hx
  · refine Or.inl ⟨h1, x, h3, h4, fun q hq => RingHom.mem_ker.1 ?_⟩
    exact sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)) hq
  · refine Or.inr ⟨h1, x, h3, h4, fun q hq => RingHom.mem_ker.1 ?_⟩
    exact sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)) hq

theorem w038826 {m : ℕ} (hm : m ≠ 0) {o : Fin (S.r + 1)} (ho : S.ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (S.r + 1)) S.E)) [I.IsPrime]
    (w307406 : ∀ q, (∀ p x, p ∈ {p : S.G.v294081 S.E | m • p = 0} → p.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I) : (v932501 S {p : S.G.v294081 S.E | m • p = 0} o I).Finite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let A := MvPolynomial (Fin (S.r + 1)) S.E ⧸ I
  let K := FractionRing A
  let ξ : Fin (S.r + 1) → K := fun l => algebraMap A K (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A K (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom S.E A K).comp (Ideal.Quotient.mkₐ S.E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  have w293047 : ∀ q, aeval ξ q = 0 ↔ q ∈ I := fun q => by
    rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A K), Ideal.Quotient.eq_zero_iff_mem]
  have hmem : ∀ q, (∀ p x, p ∈ {p : S.G.v294081 S.E | m • p = 0} → p.v753664 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → aeval ξ q = 0 := fun q h => (w293047 q).2 (w307406 q h)
  have w938824 : ξ o = 1 := by
    have := hmem (X o - 1) fun p x _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have w915232 : ∀ i, aeval ξ (S.ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap S.E]
    refine hmem _ fun p x _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.v754373 S.homogeneous i
  have hIn : S.ω.w402805 o ξ := ⟨ho, w938824, w915232⟩
  obtain ⟨P, hP⟩ := v294081.w345183 (ω := S.ω) S.homogeneous w915232 ⟨o, ho, by rw [w938824]; exact one_ne_zero⟩
  let P' : S.G.v294081 K := P
  have hφ : ∀ x : Fin (S.r + 1) → S.E, (∀ q ∈ I, eval x q = 0) →
      ∃ φ : A →ₐ[S.E] S.E, ∀ q, φ (Ideal.Quotient.mk I q) = eval x q := fun x hx =>
    ⟨Ideal.Quotient.liftₐ I (aeval x) fun a ha => hx a ha,
      fun q => rfl⟩
  let i : A →ₐ[S.E] K := IsScalarTower.toAlgHom S.E A K
  have hi : Function.Injective i := IsFractionRing.injective A K
  let z : Fin (S.r + 1) → A := fun l => Ideal.Quotient.mk I (X l)
  have hPz : P'.v753664 fun l => i (z l) := hP
  obtain ⟨b, c, hc, w501297⟩ := v294081.w940428 S.homogeneous (0 : S.G.v294081 S.E)
  have hwH : (m • P').v753664 (m • P').1.rep := v294081.w627354 _
  have w762077 : ∀ a, ∃ α β : A, β ≠ 0 ∧ (m • P').1.rep a = algebraMap A K α / algebraMap A K β := fun a => by
    obtain ⟨α, β, hβ, h⟩ := IsFractionRing.div_surjective (A := A) ((m • P').1.rep a)
    exact ⟨α, β, nonZeroDivisors.ne_zero hβ, h.symm⟩
  choose α β hβ hαβ using w762077
  have w413635 : ∀ a, algebraMap A K (β a) ≠ 0 := fun a =>
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).2 (hβ a)
  have w036682 : ∀ a, α a * β b - α b * β a * algebraMap S.E A (c a) = 0 := by
    intro a
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (α a * β b - α b * β a * algebraMap S.E A (c a))
    rw [← hq, Ideal.Quotient.eq_zero_iff_mem]
    refine w307406 q fun p x hpT hpx hxo hxI => ?_
    obtain ⟨φ, w125346⟩ := hφ x hxI
    obtain ⟨J, w513829, -⟩ := w192698.w382609.w255103 S i hi φ
    have w836293 : (fun l => φ (z l)) = x := funext fun l => by simp [z, w125346]
    have hPp : (P', p) ∈ J := (w513829 _ _).2 ⟨z, hPz, by rw [w836293]; exact hpx⟩
    have hmp := J.nsmul_mem hPp m
    rw [Prod.smul_mk, show m • p = 0 from hpT] at hmp
    obtain ⟨u, hu1, hu2⟩ := (w513829 _ _).1 hmp
    obtain ⟨t, ht, hte⟩ := hwH.w317189 hu1
    obtain ⟨μ, hμ, w421773⟩ := w501297.w317189 hu2
    have hia : i (u a) = t * (m • P').1.rep a := congrFun hte a
    have hib : i (u b) = t * (m • P').1.rep b := congrFun hte b
    have hφa : φ (u a) = μ * c a := congrFun w421773 a
    have w316684 : φ (u b) = μ := by rw [congrFun w421773 b, Pi.smul_apply, smul_eq_mul, hc.2.1, mul_one]
    have hA : u a * α b * β a = u b * α a * β b := by
      apply hi
      simp only [map_mul]
      show i (u a) * algebraMap A K (α b) * algebraMap A K (β a) =
        i (u b) * algebraMap A K (α a) * algebraMap A K (β b)
      rw [hia, hib, hαβ a, hαβ b]
      have e1 := div_mul_cancel₀ (algebraMap A K (α a)) (w413635 a)
      have e2 := div_mul_cancel₀ (algebraMap A K (α b)) (w413635 b)
      linear_combination (t * algebraMap A K (α b)) * e1 - (t * algebraMap A K (α a)) * e2
    have hE := congrArg φ hA
    simp only [map_mul, hφa, w316684] at hE
    rw [← w125346, hq]
    simp only [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have : μ * (φ (α a) * φ (β b) - φ (α b) * φ (β a) * c a) = 0 := by linear_combination -hE
    exact (mul_eq_zero.1 this).resolve_left hμ
  have hwc : ∀ a, (m • P').1.rep a = (m • P').1.rep b * algebraMap A K (algebraMap S.E A (c a)) := by
    intro a
    have h := congrArg (algebraMap A K) (w036682 a)
    simp only [map_sub, map_mul, map_zero] at h
    rw [hαβ a, hαβ b, div_eq_iff (w413635 a), div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (w413635 b)]
    linear_combination h
  have hwb : (m • P').1.rep b ≠ 0 := by
    intro h0
    apply hwH.v915263
    funext a
    rw [hwc a, h0, zero_mul]
    rfl
  have w780938 : m • P' = S.const K 0 := by
    refine v294081.v753664.ext hwH ?_
    have hw : (m • P').1.rep = (m • P').1.rep b • fun l => algebraMap S.E K (c l) :=
      funext fun a => by rw [hwc a, ← IsScalarTower.algebraMap_apply]; rfl
    rw [hw]
    exact (S.G.w508735 S.homogeneous _ w501297).smul hwb
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have w225853 : ∀ (D : Derivation S.E K K) l, D (ξ l) = 0 := by
    intro D l
    have w107972 : ∀ a, S.ω.v080867 a o ξ (D.restrictScalars S.k) = 0 := by
      intro a
      have h2 : S.G.v489398 S.homogeneous a (D.restrictScalars S.k) (m • P') =
          m • S.G.v489398 S.homogeneous a (D.restrictScalars S.k) P' := map_nsmul _ _ _
      rw [w780938, map_zero, map_zero] at h2
      rw [← S.G.w326862 S.homogeneous a _ hP hIn]
      have h3 : (m : K) * S.G.v489398 S.homogeneous a (D.restrictScalars S.k) P' = 0 := by
        rw [← nsmul_eq_mul]; exact h2.symm
      exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hm)
    exact S.spanning K o ξ hIn (D.restrictScalars S.k) w107972 l
  have halg : ∀ l, ∃ e : S.E, algebraMap S.E K e = ξ l := by
    intro l
    have hint : IsIntegral S.E (ξ l) :=
      (w671996.w832477 fun D => w225853 D l).isIntegral
    exact minpoly.mem_range_of_degree_eq_one S.E (ξ l)
      (IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint))
  choose e he using halg
  have hXe : ∀ l, X l - C (e l) ∈ I := fun l => (w293047 _).1 (by simp [he l])
  have hx : ∀ x : Fin (S.r + 1) → S.E, (∀ q ∈ I, eval x q = 0) → x = e := fun x hxI =>
    funext fun l => by simpa [sub_eq_zero] using hxI _ (hXe l)
  refine Set.Subsingleton.finite ?_
  rintro p ⟨-, x, hpx, -, hxI⟩ p' ⟨-, x', w031730, -, w528797⟩
  rw [hx x hxI] at hpx
  rw [hx x' w528797] at w031730
  exact hpx.ext w031730

end w272833

theorem w877796 : w272833 := by
  intro S m hm
  classical
  let T : Set (S.G.v294081 S.E) := {p | m • p = 0}
  have hcov : T ⊆ ⋃ o ∈ {o : Fin (S.r + 1) | S.ω.Λ o = ∅}, w272833.v932501 S T o ⊥ := by
    intro p hp
    obtain ⟨o, x, hx, hpx⟩ := v294081.w940428 S.homogeneous p
    exact Set.mem_biUnion hx.1 ⟨hp, x, hpx, hx.2.1, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Set.toFinite _) fun o ho => ?_) hcov
  exact w272833.w150936 S T o (fun I _ w307406 => w272833.w038826 S hm ho I w307406) ⊥

end w387988.w430892
