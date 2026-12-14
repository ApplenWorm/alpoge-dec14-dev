import P.M81053
import P.M34939

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.w771673.N
open Set Function w581521.w704916.P w581521.w934757 NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂ eval₂Hom)
open w397618 (w340002 w534253 w057085 Is)
open w167885 (w128585 w957932 w568236)
open w399838 w399838.C

section
variable {A B τ : Type} [CommRing A] [CommRing B] {R : ℕ}
theorem w983425 {S : Subring B} (κ' : A →+* S) (t' : τ → S) {κ : A →+* B} {t : τ → B} (h1 : ∀ a, (κ' a).1 = κ a)
    (h2 : ∀ b, (t' b).1 = t b) : Injective (eval₂Hom κ' t') ↔ Injective (eval₂Hom κ t) := by
  rw [show eval₂Hom κ t = S.subtype.comp (eval₂Hom κ' t') from MvPolynomial.ringHom_ext (by simp [h1]) (by simp [h2])]
  exact (Injective.of_comp_iff Subtype.val_injective _).symm
theorem w082227 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : w901829 R (f ∘ ρ) (f a)) : w901829 R ρ a :=
  h.imp fun P p => ⟨p.1, i (p.2.trans (AlgHom.congr_fun (MvPolynomial.comp_aeval ρ f.toIntAlgHom) P).symm)⟩
theorem w635760 {ρ : τ → A} {a : A} (h : w901829 R ρ a) : a ∈ Subring.closure (range ρ) := by
  obtain ⟨P, -, rfl⟩ := h
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (Subring.subset_closure (mem_range_self i)) _)
theorem w131579 (f : A →+* B) (i : Injective f) {ρ : τ → A} {a : A} (h : f a ∈ Subring.closure (range (f ∘ ρ))) :
    a ∈ Subring.closure (range ρ) := by
  rw [range_comp, ← RingHom.map_closure] at h
  obtain ⟨a', p, e⟩ := h
  exact i e ▸ p
end
variable {T : w534253} {D : w063846} {o : w057085 T D} {m : T.w558391} {s : w933418.v088177} {l : ℕ} {H : w692049.w555103 s.N l}
  {𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)} {E₀ : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem w850729 {O : Subring w340002} {R : ℕ} (h : ∀ z, w123946 R z → z ∈ O) {f : T.R} (p : M.w467740 m R f) : f ∈ Algebra.adjoin O (range m.z) := by
  obtain ⟨P, p, rfl⟩ := p
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun e _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, h _ (p.2 e)⟩ : O)) (prod_mem fun i _ => pow_mem (w622489 i) _)
theorem w352793 (pt : w188430) (a : v930451 o m H 𝒬 E₀) (u0 : a.u ≠ 0) (e : a.A →+* ℂ) : ∃ g, v463352 a.P 𝒬 e g := by
  obtain ⟨σ, x, h⟩ := ((pt T m _).1 a.tov204123).2.2 u0 e
  obtain ⟨g, p⟩ := (a.fr x _ h).1
  have := v187437 p σ.symm.toRingHom
  rw [show σ.symm.toRingHom.comp (σ.toRingHom.comp e) = e from RingHom.ext fun _ => σ.symm_apply_apply _] at this
  exact ⟨_, this⟩

theorem v537254 (pt : w188430) {C₀ C : D.v410370} (w226457 : Is o 1 C₀ 3 m) {ε : m.κ ≃ Fin (C.r 3)} (is : Is o 1 C 3 m)
    (li : w464112.w900565 C o m ε) {r : ℕ} (a : Fin r → v930451 o m H 𝒬 E₀) (u0 : ∀ i, (a i).u ≠ 0) (hk : ∀ i j, w940399 (a i) (a j)) {K : w167885.w559729}
    (w413455 : FiniteDimensional ℚ K) (j : K →+* w340002) (hj : ∀ a, (j a).1 = a) (w959505 : C.ζ 3 ∈ K) {ξ : 𝓞 K} {d₀ N₀ N' R₀ : ℕ}
    {ϑ : Fin 2 → w340002} (d0 : 0 < d₀) (n0 : 0 < N₀) (v1 : d₀ ∣ N₀) (v2 : 2 ∣ N₀) (v3 : (w825663 s.L ℤ).det.natAbs ∣ N₀) (w490815 : N' ∣ N₀)
    (t0 : ϑ 0 = j ξ) (t1 : ϑ 1 = (d₀ : w340002)⁻¹) (cs : ∀ i, ↑(a i).cs = range ϑ) {O : Subring w340002} (hO : O = .closure (range ϑ))
    (w902116 : ∀ b : 𝓞 K, j b ∈ O) (w511153 : ∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ i, b i ∈ Algebra.adjoin O (range m.z)) ∧
      m.v454453 c ^ k = ∑ i, b i * (a i).u) (ρ : ∀ i, Fin 2 ⊕ Option m.κ → (a i).A)
    (r1 : ∀ i, T.φ (ρ i (.inl 0)) = T.ι (algebraMap w340002 T.R (ϑ 0)))
    (r2 : ∀ i l, T.φ (ρ i (.inr (some l))) = T.ι (m.z l) / T.ι (m.z ((a i).I 0))) (w049053 : T.k ≤ R₀) (w570637 : w892023 R₀ ξ)
    (w707046 : ∀ i, IsJacobsonRing (a i).A)
    (st : ∀ i (N : ℕ), 0 < N → w957932 (algebraMap (a i).A (Localization.Away (N : (a i).A)) ∘ (a i).P.t) →
      (∀ e : (a i).A →+* ℂ, ∃ g, v463352 (a i).P 𝒬 e g) → w957932 (algebraMap (a i).A (Localization.Away (N' : (a i).A)) ∘ (a i).P.t) ∧
        w842945 N₀ (a i).P 𝒬 ∧ w146923 N₀ R₀ (ρ i) (a i).P 𝒬) :
    ∃ (W : w128585 D C s K) (ψ : W.F ≃+* T.F), w247625 R₀ W ∧ w167885.w445784 o m ε W ψ ∧ ∀ G : W.w706838 H N₀ → W.w706838 H N₀, w568236 (G · |>.fin) ∧
      w568236 (G · |>.gen) ∧ w568236 (G · |>.w511153) ∧ w568236 (G · |>.w368920) ∧ w568236 (G · |>.w657628) ∧ w568236 (G · |>.fr) ∧ w568236 (G · |>.w754461) ∧ w568236 (G · |>.hk) := by
  classical
  have va := w633122
  choose δ hδ using fun i => w117276 (m.w617143 i)
  obtain ⟨c1, c2⟩ := w344779 O is li
  have w752463 : ∀ i, ∀ c ∈ (a i).cs, c ∈ O := fun i c p => hO.ge (Subring.subset_closure ((cs i).le p))
  have w204465 := fun j => (w206807 (a j).tov204123 (w752463 j)).1
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) w340002), (∀ e, Q.coeff e ∈ O) ∧ Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (w206807 (a j).tov204123 (w752463 j)).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, w780697⟩ := d1
    obtain ⟨k', u', w991243, u4⟩ := w385141.v227210 fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p', p, e⟩ := w023868 ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (w534253.w288762 (m.w617143 _)
      fun t x => by simp [fun i => w197550.1 (m.w617143 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (w204465 j)
      ⟨k + k', _, mul_mem u1 w991243, by rw [pow_add, w780697, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p', p, by simpa using e⟩
  choose A hA k d Q w430135 hQ w137746 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) w340002), (∀ j e, (b j).coeff e ∈ O) ∧ (q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1)) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, w747348, w583709⟩ := w511153 c p
      exact (w515467 ε w204465 w747348 w583709 (prod_mem fun _ _ => w622489 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, 0, fun _ _ => zero_mem O, (absurd · h)⟩
  choose M b w246440 hb using V
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have w904820 : ∀ N, d₀ ∣ N → ∀ c ∈ range ϑ, ∃ b, κ b = N * c := by
    rintro _ ⟨N, rfl⟩
    exact forall_mem_range.2 (Fin.forall_fin_two.2 ⟨⟨(d₀ * N : ℕ) * ξ, by rw [map_mul, map_natCast, t0]; rfl⟩, N, by
      rw [map_natCast, t1, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 d0.ne'), one_mul]⟩)
  have w510753 := fun i N w314287 (v : d₀ ∣ N) => ring1 (a i).tov204123 (hδ _) κ hγ w314287 (fun q p => w904820 N v q ((cs i).le p)) rfl
  have hw : ∀ i l, w942977 (a i).tov204123 (δ ((a i).I 0)) (κ ∘ γ) l ∈ (a i).A := fun i => by
    have t := Subring.closure_le.1 (w085926 (a i).tov204123 (hδ _)).ge
    rintro (l | _ | l)
    exacts [(Subring.closure_le (t := (a i).A.comap (algebraMap w340002 T.F))).2 (fun c p => t (.inr (.inl ⟨c, (cs i).ge p, rfl⟩)))
      (hO.le (w902116 (γ l))), t (.inl rfl), t (.inr (.inr ⟨l, rfl⟩))]
  have w661122 := fun i N w314287 (v : d₀ ∣ N) => v108557 w314287 (w510753 i N w314287 v).2.1 (hw i)
  have ch := fun i => (((va T).2.2 m _).2 (a i).tow688233).1
  have w994966 := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((w510753 i d₀ d0 dvd_rfl).2.1 ((w994966 i e).1 ▸ ((a i).P.t e).2)) ((w510753 i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => w796496 (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap w340002 T.F), w089470]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap w340002 T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => w796496 (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (w980391 K)
    _ _ _ (hx i) (fun e c => w089470 (algebraMap w340002 T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  have w465623 : ∀ i, Injective (MvPolynomial.eval₂Hom ((algebraMap w340002 T.F).comp κ) (a i).t) := fun i =>
    have p := w510753 i _ (mul_pos d0 (d2 i)) (dvd_mul_right _ _)
    (w983425 (((algebraMap w340002 T.F).comp κ).codRestrict _ p.1) (Subring.inclusion p.2.1 ∘ (a i).P.t) (fun _ => rfl)
      fun e => (w994966 i e).1).1 (w858828 (e2 i _ (mul_pos d0 (d2 i)) (dvd_mul_left _ _) _ _ (fun _ => rfl) fun e => (w994966 i e).1))
  replace st := fun i => st i _ (mul_pos d0 (d1 i)) (by
      let := (Subring.inclusion (w510753 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)).2.1).toAlgebra
      have := w661122 i _ (mul_pos d0 (d1 i)) (dvd_mul_right _ _)
      exact w075998 (B := w421579 (w942977 (a i).tov204123 (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i)) (dvd_refl (d₀ * d₁ i))
        (e1 i _ (mul_pos d0 (d1 i)) (dvd_mul_left _ _) _ _ (fun z => (map_intCast (Subring.subtype (w421579 (w942977 (a i).tov204123
          (δ ((a i).I 0)) (κ ∘ γ)) (d₀ * d₁ i))) z).trans
          (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (w994966 i e).1)) (w352793 pt (a i) (u0 i))
  clear e1 e2
  have w451517 : ∀ (S : Type) [CommRing S], (w825663 s.L S).det = ((w825663 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 s.L ℤ)).symm
  obtain ⟨a₀, hE⟩ := w074666 κ (w904820 N₀ v1) (E := ⋃ i, ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs)) (Set.toFinite _) (by
    have : ∀ P : MvPolynomial (Fin (C.r 3)) w340002, (∀ e, P.coeff e ∈ O) → (P.coeffs : Set w340002) ⊆ Subring.closure (range ϑ) :=
      fun P h z p => by obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p; exact hO.le (h e)
    exact iUnion_subset fun i => union_subset (this _ (w430135 i)) (iUnion_subset fun q => this _ (w246440 q i)))
  obtain ⟨N₂, hN⟩ : ∃ N₂, N₂ = N₀ ^ (a₀ + 1) := ⟨_, rfl⟩
  rw [← hN] at hE
  have w384715 : ∀ (P : MvPolynomial (Fin (C.r 3)) w340002) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set w340002) →
      ∃ P', MvPolynomial.map κ P' = .C (N₂ : w340002) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact hE _ (mem_iUnion.2 ⟨i, h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q))⟩)
  choose Q' hQ' using fun i => w384715 (Q i) i subset_union_left
  choose b' hb' using fun q i => w384715 (b q i) i ((subset_iUnion (fun q => ((b q i).coeffs : Set w340002)) q).trans subset_union_right)
  choose L ev hL w136914 using (va T).1 ⊥
  choose π hπ _ using (va T).2.1
  choose ζ hζ using fun g l => (T.w101846 _).2 ⟨1, _, _, w534253.w230087 (g := g⁻¹) (m.w617143 (ε.symm l)), T.w450665.2, rfl⟩
  choose c hc1 w009678 using fun i i' g => hk i i' g (π g) (hπ g)
  have R := fun i => w510753 i N₀ n0 v1
  let w298430 : T.G → T.F ≃ₐ[w340002] T.F := fun g => .ofBijective ⟨π g, fun q => T.φ.injective ((hπ g _).trans (by
    rw [show T.φ (algebraMap w340002 T.F q) = _ from w285644 q, w584038]; exact congrArg _ ((T.ρ g⁻¹).commutes q)))⟩
    ⟨(π g).injective, w212521 va (hπ g)⟩
  let W : w128585 D C s K := ⟨T.F, fun y => L (o.sec y), fun y => ev (o.sec y), fun α => w298430 (invFun o.mat α), T.k,
    fun α => ζ (invFun o.mat α), (algebraMap w340002 T.F).comp κ, r, fun i => ε ((a i).I 0),
    fun i => (X (ε ((a i).I 0)) * ∏ l ∈ A i, X l) * Q' i, fun i => w421579 (w942977 (a i).tov204123 (δ _) (κ ∘ γ)) N₀,
    fun i => up (a i).P (Subring.inclusion (R i).2.1) fun e => v163401 _ ((a i).d e) ((R i).2.2.2.1 e), fun i => (a i).d, 𝒬, E₀,
    fun i => (a i).E, fun i i' α => c i i' (invFun o.mat α)⟩
  have w583643 := leftInverse_invFun o.inj.1
  have w454046 : ∀ x f z, W.w820043 (o.pr x) f z ↔ Val ⊥ x f z := fun x f z => by
    obtain ⟨t, e⟩ := (o.im.2 _ _).1 (o.sc _ (w781586 o x)).1.symm
    exact (and_iff_right (w781586 o x)).trans ((hL _ f z).symm.trans (e.symm ▸ ⟨fun h => inv_smul_smul t x ▸ v210575 t⁻¹ h, v210575 t⟩))
  have w617143 : ∀ l, T.φ (W.ζ 1 l) = T.ι (m.z (ε.symm l)) / T.ι T.ν := fun l => by
    have := hζ (invFun o.mat (o.mat 1)) l
    rw [map_one] at this
    exact this.trans (by rw [← map_one o.mat, w583643]; simp)
  have wf : ∀ i, W.f i = δ (ε.symm i) ∘ m.z ∘ ε.symm := fun i => funext fun l => T.φ.injective ((map_div₀ _ _ _).trans (by
    rw [w617143, w617143, div_div_div_cancel_right₀ (w726514 T.w450665.1), Function.comp_apply, Function.comp_apply, hδ _ _ _ (m.w617143 _), pow_one]))
  have w574703 : ∀ i P, eval₂ W.κ (W.f i) P = δ (ε.symm i) (aeval (m.z ∘ ε.symm) (MvPolynomial.map κ P)) := fun i P => by
    rw [wf, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have w413722 : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₂ * (a i).u ^ (k i + 1) := fun i => by
    rw [← w137746]; simp [W, hQ', mul_left_comm]
  have w132972 : ∀ i, W.h (W.i i) i 1 = N₂ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (w574703 _ _).trans (by
    rw [w413722, show W.i i = ε _ from rfl, ε.symm_apply_apply, map_mul, map_natCast, map_pow])
  have sl : ∀ i x, W.S i ≤ W.L (o.pr x) ↔ T.ev x (a i).u ≠ 0 := fun i x => ⟨fun h => w927746 _ (hδ _) (u0 i) fun f p =>
    ⟨_, (w454046 x f _).1 ⟨w781586 o x, h ((R i).2.1 p), rfl⟩⟩, fun h => (R i).2.2.1 _ (fun f p => ((w454046 x f _).2 (v584202
      ((((pt T m _).1 _).2.1 x h).choose_spec.2 ⟨f, p⟩))).2.1) fun q _ => ((w454046 x _ _).2 (w229157 ⊥ x q)).2.1⟩
  have w156992 : ∀ i x (e : W.S i →+* ℂ), W.w300491 (o.pr x) e → (a i).w588642 x (e.comp (Subring.inclusion (R i).2.1)) := fun i x e h => by
    obtain ⟨e', p⟩ := ((pt T m _).1 _).2.1 x ((sl i x).1 fun f p => (h ⟨f, p⟩).2.1)
    exact ⟨p.1, fun f => w415272 (v584202 (p.2 f)) ((w454046 x _ _).1 (h (Subring.inclusion (R i).2.1 f))) ▸ p.2 f⟩
  have un := fun i => w747195 (w942977 (a i).tov204123 (δ ((a i).I 0)) (κ ∘ γ)) n0
  have w087246 : ∀ i, (W.P i).v364617 := fun i => w140301 (a i).ok.1 (fun e f => Subtype.ext ((w994966 i e).2 f).symm) fun e e' f =>
    Subtype.ext (sub_eq_zero.1 (kl i ⁅(a i).d e, (a i).d e'⁆ f fun t => by
      rw [Derivation.commutator_apply, ((a i).ht t).2, ((a i).ht t).2]; split_ifs <;> simp))
  have w105579 : ∀ i, w265173 s (W.S i) := fun i => ⟨isUnit_of_dvd_unit ((Nat.cast_two (R := W.S i)).symm.dvd.trans (Nat.cast_dvd_cast v2))
    (un i), isUnit_of_dvd_unit ((w451517 _).dvd.trans ((Int.cast_dvd_cast _ _ (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 v3))).trans
      (Int.cast_natCast N₀).dvd)) (un i)⟩
  have w358612 : ∀ i, w167885.w957932 (W.P i).t := fun i => by
    let := (Subring.inclusion (R i).2.1).toAlgebra
    have := w661122 i N₀ n0 v1
    exact w075998 (B' := w421579 (w942977 (a i).tov204123 (δ ((a i).I 0)) (κ ∘ γ)) N₀) w490815 (st i).1
  have w862949 : w167885.w445784 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, w285644, w454046,
    fun g f => (congrArg (fun g => T.φ (π g f)) (w583643 g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (w583643 g)).trans (by rw [hζ, div_mul_cancel₀ _ (w726514 T.w450665.1)])⟩
  have w343697 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have wz : ∀ i l, T.φ (W.f (W.i i) l) = T.ι (m.z (ε.symm l)) / T.ι (m.z ((a i).I 0)) := fun i l => by
    rw [wf, show W.i i = ε _ from rfl, ε.symm_apply_apply]
    exact (hδ _ _ _ (m.w617143 _)).trans (by rw [pow_one])
  have w330112 : w247625 R₀ W := ⟨w049053, ξ, w570637, fun i => ⟨fun e => ⟨ε ((a i).I (e.cast (a i).hn).succ), T.φ.injective ((wz i _).trans (by
      rw [ε.symm_apply_apply]; exact ((congrArg T.φ (w994966 i e).1).trans ((a i).ht e).1).symm))⟩,
    (Subring.inclusion (R i).2.1 ∘ ρ i) ∘ fun o => o.elim (.inl 0) fun l => .inr (some (ε.symm l)), by
      rintro (_ | l)
      exacts [T.φ.injective ((r1 i).trans (by rw [t0]; exact (w285644 _).symm)), T.φ.injective ((r2 i _).trans (wz i l).symm)],
    w773684 _ (by
      let := (Subring.inclusion (R i).2.1).toAlgebra
      have := w661122 i N₀ n0 v1
      have := w707046 i
      exact w703395.w973498 R₀ N₀ s _ _ (w421579 (w942977 (a i).tov204123 (δ ((a i).I 0)) (κ ∘ γ)) N₀) (ρ i) (a i).P (W.P i) 𝒬
        ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun e => ⟨rfl, rfl, fun f => Subtype.ext ((w994966 i e).2 f).symm⟩⟩ (st i).2.2)⟩⟩
  refine ⟨W, .refl _, w330112, w862949, fun _ =>
    ⟨⟨w413455, w959505, n0, fun f q e => congrArg (algebraMap w340002 T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, w343697 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨(a₀ + 1) * 2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨w358612 i, w087246 i, w105579 i, fun _ _ => rfl, fun κ' h => w758826 κ' (w358612 i)
        ((w983425 κ' _ h fun e => (w994966 i e).1).2 (w465623 i))⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h w661122 w579066 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [w132972, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp, hN]
    exact ((R i).2.2.2.2 _ (u0 i)).trans (w682731 n0 _ _ a₀)
  · rw [w132972]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (hN.trans_ne (pow_ne_zero _ n0.ne'))) (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (w726514 (u0 i)) (pow_ne_zero _ (w726514 ((w771673.w206807 (a i).tov204123).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    rw [pow_mul, ← Nat.cast_pow, ← hN]
    simp only [w574703, map_mul, w413722, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := (st i).2.1 p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 z))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
    obtain ⟨R₂, _, ι', ψ, y', p1, p2, w042049, w182631⟩ := push _ ι h1 x y h3 (iterateFrobenius F p e) h h4
    exact ⟨R₂, _, ι', g.map ψ, y', p1, w507156.2 (p2 ▸ v187437 h2 ψ), w042049, w182631⟩
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨f1, f2, w207706, -⟩ := (a i).fr x _ (w156992 i x e h)
    refine ⟨f1.imp fun _ => w507156.2, fun g q => (f2 g (w507156.1 q).1).imp_right (· (w507156.1 q)), fun β q => ?_⟩
    have t : ∀ (β : w473129 D.n) y, w933418.v159054 (D := D) (D' := D) (w933418.w277309 β.1) y = v089970 β y := fun β y =>
      congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
    have hm : ∀ β ∈ D.w499190 3, D.Hom D (w933418.w277309 β.1) := fun β q => ⟨w581521.L.w787498 (v783488.w851393.w206181 q), fun y p =>
      (congrArg (· ∈ D.X) (t β y)).mpr (w964983.P.w893910 (v783488.w851393.w206181 q) p)⟩
    obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨1, one_pos, hm β q, _, hm _ (inv_mem q), (w581521.L.w619373 β).2, (w581521.L.w619373 β).1, by simp⟩
    have := w207706 g ((w226457.w499190 g).2 ⟨β, q, by simp [e]⟩)
    rw [o.eqv, e, t] at this
    exact (congrArg ((a i).E _ * ·) (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)).trans this
  · obtain ⟨x, rfl⟩ := o.im.1.ge (h 0).1
    obtain ⟨e₁, h1⟩ := (a i).w754461 x w (w156992 i x _ h).1 w661122 w579066
    have : ∀ z, ∃ e : W.S i →+* ℂ, T.ev (o.sec (w z)) (a i).u ≠ 0 → W.w300491 (o.pr (o.sec (w z))) e := fun z => by
      by_cases q : T.ev (o.sec (w z)) (a i).u ≠ 0
      exacts [⟨(W.ev _).comp (Subring.inclusion ((sl i _).2 q)), fun _ f => ⟨w781586 o _, _, rfl⟩⟩, ⟨e₀, (absurd · q)⟩]
    choose e he using this
    refine ⟨e, (h1.eventually_nhds.and (Metric.ball_mem_nhds 0 one_pos)).mono fun z ⟨p, q⟩ => ?_⟩
    obtain ⟨p1, p2, w042049⟩ := p.self_of_nhds
    have t : ∀ f, (e · (Subring.inclusion (R i).2.1 f)) =ᶠ[𝓝 z] (e₁ · f) := fun f => p.mono fun z p =>
      w415272 ((w156992 i _ _ (he z p.1.1)).2 f) (p.1.2 f)
    refine ⟨(o.sc _ (w661122.2.1 z q)).1 ▸ he z p1.1, fun f => ?_, fun u v => (w042049 u v).congr_deriv
      (congrArg (fun M : w427199 s.N ℂ => (M * (a i).E (w z)) u v)
      (Finset.sum_congr rfl fun u _ => congrArg₂ _ (t _).deriv_eq.symm (Matrix.ext fun _ _ => (t _).self_of_nhds.symm)))⟩
    obtain ⟨f', t', e'⟩ := (R i).2.2.1 (Subring.map (W.S i).subtype
      { carrier := {f | DifferentiableAt ℂ (e · f) z}
        mul_mem' := fun p q => by simpa only [mem_setOf_eq, map_mul] using DifferentiableAt.fun_mul p q
        one_mem' := by simp
        add_mem' := fun p q => by simpa only [mem_setOf_eq, map_add] using DifferentiableAt.fun_add p q
        zero_mem' := by simp
        neg_mem' := fun p => by simpa only [mem_setOf_eq, map_neg] using DifferentiableAt.fun_neg p })
      (fun f u => ⟨_, (p2 ⟨f, u⟩).differentiableAt.congr_of_eventuallyEq (t _), rfl⟩) (fun c u => ⟨⟨_, u⟩,
        (differentiableAt_const (c : ℂ)).congr_of_eventuallyEq (p.mono fun z p =>
          w415272 ((w454046 _ _ _).1 (he z p.1.1 ⟨_, u⟩)) (w229157 ⊥ _ c)), rfl⟩) f.2
    exact (congrArg (fun f => DifferentiableAt ℂ (e · f) z) (Subtype.ext e' : f' = f)).mp t'
  · obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, h⟩
    rw [show W.π (o.mat g) = w298430 g from congrArg w298430 (w583643 g), show W.c i i' (o.mat g) = c i i' g from congrArg _ (w583643 g)]
    refine ⟨⟨fun e => ⟨fun _ => rfl, fun f => (w298430 g).symm.injective ?_⟩, (hc1 i i' g).lie, (hc1 i i' g).w392085, (hc1 i i' g).flat,
      (hc1 i i' g).jac⟩, fun y p q q' => ?_⟩
    · refine (ch i' (.mk' (AddMonoidHom.mk' (fun f => (w298430 g).symm ((a i).d e (w298430 g f))) (by simp)).toIntLinearMap
        fun f f' => by simp) f).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => ((map_mul _ _ _).trans (congrArg₂ _
        (congrArg (fun z => (w298430 g).symm ((a i).d e (w298430 g z))) (w994966 i' t).1) ((w298430 g).symm_apply_apply _))).symm
    · obtain ⟨x, rfl⟩ := o.im.1.ge p
      rw [← o.eqv] at q' ⊢
      exact (w009678 i i' g x ((sl i x).1 q) ((sl i' _).1 q')).imp fun _ h => ⟨fun u v => (w454046 _ _ _).2 (h.1 u v), h.2⟩

open w424436 (up w389279 w774495 w244288 w578259 w174985 w309205 w365017 w122134 w583709) in
theorem w416768 {F : ℕ → ℕ} (g : w399838.w265480 F) (pt : w188430) (vb : w081170 F) (w086941 : w092158 F) (w036286 : w850626 F) (sl : w152561 F) : w007885 (w733626 F) :=
    fun T D o C₀ m w226457 C ε R s l H ν 𝒬 E₀ is li w942729 sh w296653 al => by
  classical
  have b : w524132 R := w942729.2.1.1.1
  obtain ⟨ξ, d₀, d0, d1, w902116, el, cl, w085426⟩ := w086941 (F R) (w774495 g b)
  have w959505 : C.ζ 3 ∈ M.w976467 (F R) := IntermediateField.subset_adjoin _ _ (w060607.w758391 al (w389279 g R))
  obtain ⟨R₂, e2⟩ : ∃ x, F (F R) = x := ⟨_, rfl⟩
  obtain ⟨R₃, w694113⟩ : ∃ x, F R₂ = x := ⟨_, rfl⟩
  obtain ⟨R₄, w033666⟩ : ∃ x, F R₃ = x := ⟨_, rfl⟩
  obtain ⟨R₅, w574061⟩ : ∃ x, F R₄ = x := ⟨_, rfl⟩
  have l1 := w389279 g R
  have w079641 := (w389279 g _).trans_eq e2
  have w166225 := (w389279 g _).trans_eq w694113
  have w285968 := (w389279 g _).trans_eq w033666
  have w924829 := (w389279 g _).trans_eq w574061
  have w568345 : R₅.factorial ≤ F R₅ := (w060607.w414567 _).trans (w578259 g (b.trans (by omega)) (k := 1))
  have w180261 : F (F R₅) ≤ w733626 F R := by rw [← w574061, ← w033666, ← w694113, ← e2]; exact w424436.up g R 7 99
  have w412565 := w389279 g R₅
  have w497427 := w389279 g (F R₅)
  have w451517 : |(w825663 s.L ℤ).det| ≤ R₄ := by
    rw [← w033666, ← w694113, ← e2]
    exact w309205 (w365017 g (w244288 g b 3) (((Fintype.card_fin _).trans_le sh.sz.1.1).trans (w424436.up g R 0 3)) (w122134 g ⟨b, sh.sz.1⟩))
  have w450000 := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det (R := ℚ) (w825663 s.L ℤ)).trans_ne (sh.w739279.1 ▸ sh.w739279.2.1.w825663)))
  have w493100 : 2 ≤ R := w583709 b
  rw [e2] at d1 w902116 el w085426
  refine ⟨F R, by omega, R₅.factorial, by omega, l1, R₅.factorial_pos, Nat.factorial_dvd_factorial (by omega), ?_⟩
  have w413455 : FiniteDimensional ℚ (M.w976467 (F R)) := (congrArg (fun E : w167885.w559729 => FiniteDimensional ℚ E) w902116.2).mpr
    (IntermediateField.adjoin.finiteDimensional (map_isIntegral_int (algebraMap (M.w976467 (F R)) ℂ) (RingOfIntegers.isIntegral_coe ξ)).tower_top)
  obtain ⟨j, hj⟩ : ∃ j : (M.w976467 (F R)) →+* w340002, ∀ a, (j a).1 = a :=
    ⟨(IntermediateField.inclusion (le_algebraicClosure ℚ ℂ (M.w976467 (F R)))).toRingHom, fun _ => rfl⟩
  have w239042 : algebraMap w340002 ℂ ∘ ![j ξ, (d₀ : w340002)⁻¹] = ![((ξ : (M.w976467 (F R))) : ℂ), (d₀ : ℂ)⁻¹] :=
    funext (Fin.forall_fin_two.2 ⟨hj _, (map_inv₀ (algebraMap w340002 ℂ) _).trans (congrArg _ (map_natCast _ d₀))⟩)
  have w083187 : ∀ z : w340002, w123946 (F R) z → w901829 R₂ ![j ξ, (d₀ : w340002)⁻¹] z := fun z h =>
    w082227 (algebraMap w340002 ℂ) (RingHom.injective _) (by rw [w239042]; exact el _ (w174985 _ h))
  obtain ⟨r, a, -, hk, w511153, pd⟩ := vb T D o C₀ m w226457 R s l H ν 𝒬 E₀ R₂ _ w942729 sh w296653 w079641 (Fin.forall_fin_two.2
    ⟨w174985 (j.comp (algebraMap (𝓞 (M.w976467 (F R))) (M.w976467 (F R)))) w902116.1, w060607.w128281 (by
      simpa using w060607.w511838 (K := w340002) (c := d₀) (R := R₂) (by simpa using d1) (by omega))⟩) w083187
  choose cs ρ pd r1 r2 using pd
  rw [w694113] at pd
  let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
  obtain ⟨W, ψ, h1, h2, h3⟩ := v537254 pt w226457 is li (fun j => a (e j)) (fun j => (e j).2) (fun _ _ => hk _ _) w413455 j hj w959505
    (N' := R₄.factorial) (R₀ := w733626 F R) (ϑ := ![j ξ, (d₀ : w340002)⁻¹]) d0 R₅.factorial_pos (Nat.dvd_factorial d0 (by omega))
    (Nat.dvd_factorial two_pos (by omega)) (Nat.dvd_factorial w450000 ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le w451517)).trans w924829))
    (Nat.factorial_dvd_factorial w924829) rfl rfl (fun i => cs _) rfl (fun c => w131579 (algebraMap w340002 ℂ) (RingHom.injective _) (by
      rw [w239042, show algebraMap w340002 ℂ (j c) = _ from hj _]
      refine Subring.closure_mono ?_ (cl c)
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩])) (fun c p => by
      obtain ⟨k, b, w747348, w583709⟩ := w511153 c p
      exact ⟨k, fun j => b (e j), fun j => w850729 (fun z h => w635760 (w083187 z h)) (w747348 _), w583709.trans (Fintype.sum_of_injective
        (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _
          (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩)) fun _ => rfl).symm⟩) (fun i => ρ (e i)) (fun i => r1 _ 0) (fun i => r2 _)
    (w942729.2.1.1.2.2.2.2.1.trans (by omega)) ⟨w060607.w758391 w902116.1 (by omega), w902116.2⟩ (fun i => w703395.v511422 (pd _).1) fun i N w314287 w337609 iso => by
      have e1 := w036286 R₃ _ _ (ρ (e i)) (b.trans (by omega)) (pd _).1 _ _ N (fun b => ((pd _).2.1 b).1) w314287 w337609
      rw [w033666] at e1
      have := sl R₄ _ _ (ρ (e i)) (b.trans (by omega)) (w471176 w285968 (pd _).1) s l H ν 𝒬 _ (w661336 (by omega) sh) (a (e i)).ok.1
        (w760825 w285968 (pd _)) iso e1 _ R₅.factorial_pos (by rw [w574061])
      exact ⟨e1, this.1, w643651 ((g.mono w568345).trans w180261) this.2⟩
  exact ⟨W, ψ, h1, h2, fun p v hp n => w085426 p hp (not_le.1 fun h => n (hp.dvd_factorial.2 (by omega))) v.V v.lt, h3⟩

end w581521.w704916.w771673.N
