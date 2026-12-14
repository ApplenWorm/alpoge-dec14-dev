import P.M95016
import P.M34731
import P.M49032

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.w771673
open Set Function w581521.w704916.P w581521.w934757 NumberField Filter Topology Matrix
open MvPolynomial (aeval X eval₂)
open w397618 (w340002 w534253 w057085 Is)
open w167885 (w128585)

theorem w531508 (vb : w151294) (pt : w188430) : w167885.w771673 := fun T D o C₀ m w226457 C ε is li N K₁ w314287 fd => by
  classical
  have va := w633122
  obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, u0, hk, w511153⟩ : ∃ (s : w933418.v088177) (l : ℕ) (H : w692049.w555103 s.N l), ∃ ν 𝒬 E₀, ∃ (r : ℕ)
      (a : Fin r → v930451 o m H 𝒬 E₀), w681938 s H ν 𝒬 ∧ (∀ j, (a j).u ≠ 0) ∧ (∀ i j, w940399 (a i) (a j)) ∧ ∀ c ∈ m.χ,
        ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, b j ∈ T.v062926 m.Γ) ∧ m.v454453 c ^ k = ∑ j, b j * (a j).u := by
    obtain ⟨s, l, H, ν, 𝒬, E₀, r, a, sh, -, hk, w511153⟩ := vb T D o C₀ m w226457
    let e := (Fintype.equivFin {j // (a j).u ≠ 0}).symm
    refine ⟨s, l, H, ν, 𝒬, E₀, _, fun j => a (e j), sh, fun j => (e j).2, fun i j => hk _ _, fun c p => ?_⟩
    obtain ⟨k, b, w747348, w583709⟩ := w511153 c p
    exact ⟨k, fun j => b (e j), fun j => w747348 _, w583709.trans (Fintype.sum_of_injective (fun j => (e j).1)
      (Subtype.val_injective.comp e.injective) _ _ (fun j q => mul_eq_zero_of_right _ (not_not.1 fun z => q ⟨e.symm ⟨j, z⟩, by simp⟩))
        fun _ => rfl).symm⟩
  choose δ hδ using fun i => w117276 (m.w617143 i)
  obtain ⟨c1, c2⟩ := w344779 is li
  have w204465 := fun j => (m.full _).1 (w310433 (a j).tov204123)
  have U : ∀ j, ∃ A ∈ C.𝒯 3, ∃ (k d : ℕ) (Q : MvPolynomial (Fin (C.r 3)) w340002), Q.IsHomogeneous d ∧
      aeval (m.z ∘ ε.symm) ((X (ε ((a j).I 0)) * ∏ l ∈ A, X l) * Q) = (a j).u ^ (k + 1) := fun j => by
    obtain ⟨c, p, d1, d2, -⟩ := (w206807 (a j).tov204123).2
    obtain ⟨A, q, h⟩ := c1 c p
    obtain ⟨k, u, u1, w780697⟩ := d1
    obtain ⟨k', u', w991243, u4⟩ := w385141.v227210 fun l p => (h l p).trans d2
    obtain ⟨k, d, Q, p, e⟩ := w023868 ε (f := m.z ((a j).I 0) * ∏ l ∈ A, m.z (ε.symm l)) (j := 1 + A.card) (w534253.w288762 (m.w617143 _)
      fun t x => by simp [fun i => w197550.1 (m.w617143 i) t x, Finset.prod_mul_distrib]) (a j).hu.1 (w204465 j)
      ⟨k + k', _, mul_mem u1 w991243, by rw [pow_add, w780697, u4, mul_mul_mul_comm]⟩
    exact ⟨A, q, k, d, Q, p, by simpa using e⟩
  choose A hA k d Q hQ w137746 using U
  have V : ∀ q : Finset (Fin (C.r 3)) × Fin (C.r 3), ∃ (M : ℕ) (b : Fin r → MvPolynomial (Fin (C.r 3)) w340002), q.1 ∈ C.𝒯 3 →
      (∏ l ∈ insert q.2 q.1, m.z (ε.symm l)) ^ M = ∑ j, aeval (m.z ∘ ε.symm) (b j) * (a j).u ^ (k j + 1) := fun q => by
    by_cases h : q.1 ∈ C.𝒯 3
    · obtain ⟨c, p, v⟩ := c2 _ h q.2
      obtain ⟨_, b, w747348, w583709⟩ := w511153 c p
      exact (w515467 ε w204465 w747348 w583709 (prod_mem fun _ _ => w622489 _) v fun j => k j + 1).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨0, 0, (absurd · h)⟩
  choose M b hb using V
  obtain ⟨K, le, w413455, j, d₀, d0, hj, hE⟩ := w086941 K₁ (E := insert ⟨_, mem_algebraicClosure_iff.2 (C.base 3 three_pos dvd_rfl).2⟩
    (⋃ i, (a i).cs ∪ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs))) (Set.toFinite _)
  have : NumberField K := ⟨⟩
  obtain ⟨g, γ, hγ⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 K)
  let κ := j.comp (algebraMap (𝓞 K) K)
  have w510753 := fun i N w314287 (v : d₀ ∣ N) => ring1 (a i).tov204123 (hδ _) κ hγ w314287
    (fun q p => (hE q (.inr (mem_iUnion.2 ⟨i, .inl p⟩))).2 N v) rfl
  have ch := fun i => (((va T).2.2 m _).2 (a i).tow688233).1
  have w994966 := fun i => (a i).ok.2.1
  have hx := fun i e => And.intro ((w510753 i d₀ d0 dvd_rfl).2.1 ((w994966 i e).1 ▸ ((a i).P.t e).2)) ((w510753 i d₀ d0 dvd_rfl).2.2.2.1 e)
  have kl : ∀ i (d : Derivation ℤ T.F T.F) f, (∀ b, d ((a i).t b) = 0) → d f = 0 := fun i d f h => by simp [ch i d f, h]
  choose d₁ d1 e1 using fun i => w796496 (Int.castRingHom ℚ) Int.cast_injective (fun q => ⟨q.den, q.num, q.den_ne_zero, by simp⟩)
    _ _ _ (hx i) (fun e c => by rw [eq_ratCast, ← map_ratCast (algebraMap w340002 T.F), w089470]) (fun b c => ((a i).ht c).2 b) (kl i)
  let := ((algebraMap w340002 T.F).comp j).toAlgebra
  choose d₂ d2 e2 using fun i => w796496 (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective (w980391 K)
    _ _ _ (hx i) (fun e c => w089470 (algebraMap w340002 T.F) ((a i).d e) (j c)) (fun b c => ((a i).ht c).2 b) (kl i)
  choose d₃ d3 w694113 using fun i => (a i).ok.2.2
  obtain ⟨w451989, w485701, w033666⟩ := w420516 K
  have w451517 : ∀ (S : Type) [CommRing S], (w825663 s.L S).det = ((w825663 s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 s.L ℤ)).symm
  obtain ⟨N₀, n0, v0, v1, v2, v3, w490815, w269817⟩ : ∃ N₀, 0 < N₀ ∧ N ∣ N₀ ∧ d₀ ∣ N₀ ∧ 2 ∣ N₀ ∧ (w825663 s.L ℤ).det.natAbs ∣ N₀ ∧ w451989 ∣ N₀ ∧
      ∀ i, d₁ i ∣ N₀ ∧ d₂ i ∣ N₀ ∧ d₃ i ∣ N₀ := by
    have := Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((w451517 ℚ).symm.trans_ne (sh.w739279.1 ▸ sh.w739279.2.1.w825663)))
    refine ⟨_, (N + d₀ + 2 + (w825663 s.L ℤ).det.natAbs + w451989 + ∑ i, (d₁ i + d₂ i + d₃ i)).factorial_pos, Nat.dvd_factorial w314287 (by omega),
      Nat.dvd_factorial d0 (by omega), Nat.dvd_factorial two_pos (by omega), Nat.dvd_factorial this (by omega),
      Nat.dvd_factorial w485701 (by omega), fun i => ?_⟩
    have : d₁ i + d₂ i + d₃ i ≤ _ := Finset.single_le_sum (f := fun i => d₁ i + d₂ i + d₃ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    exact ⟨Nat.dvd_factorial (d1 i) (by omega), Nat.dvd_factorial (d2 i) (by omega), Nat.dvd_factorial (d3 i) (by omega)⟩
  have w384715 : ∀ (P : MvPolynomial (Fin (C.r 3)) w340002) i, ↑P.coeffs ⊆ ((Q i).coeffs ∪ ⋃ q, (b q i).coeffs : Set w340002) →
      ∃ P', MvPolynomial.map κ P' = .C (N₀ : w340002) * P := fun P i h => MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z p => by
    obtain ⟨e, q, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 p
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at q
    rw [MvPolynomial.coeff_C_mul]
    exact (hE _ (.inr (mem_iUnion.2 ⟨i, .inr (h (MvPolynomial.coeff_mem_coeffs e (right_ne_zero_of_mul q)))⟩))).2 _ v1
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
  have w413722 : ∀ i, aeval (m.z ∘ ε.symm) (MvPolynomial.map κ (W.U i)) = N₀ * (a i).u ^ (k i + 1) := fun i => by
    rw [← w137746]; simp [W, hQ', mul_left_comm]
  have w132972 : ∀ i, W.h (W.i i) i 1 = N₀ * δ ((a i).I 0) (a i).u ^ (k i + 1) := fun i => (w574703 _ _).trans (by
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
  have w358612 : ∀ i, w167885.w957932 (W.P i).t := fun i => e1 i N₀ n0 (w269817 i).1 _ _
    (fun z => (map_intCast (W.S i).subtype z).trans (map_intCast (algebraMap ℚ T.F) z).symm) fun e => (w994966 i e).1
  have w862949 : w167885.w445784 o m ε W (.refl _) := ⟨⟨is, li, rfl⟩, w285644, w454046,
    fun g f => (congrArg (fun g => T.φ (π g f)) (w583643 g)).trans (hπ g f), fun g l =>
      (congrArg (fun g => T.φ (ζ g l) * T.ι T.ν) (w583643 g)).trans (by rw [hζ, div_mul_cancel₀ _ (w726514 T.w450665.1)])⟩
  have w343697 : ∀ i, ∃ e, (W.U i).IsHomogeneous e := fun i => ⟨_, ((MvPolynomial.isHomogeneous_X _ _).mul
    (.prod _ _ (fun _ => 1) fun _ _ => MvPolynomial.isHomogeneous_X _ _)).mul (.of_map (f := κ) (j.injective.comp
      RingOfIntegers.coe_injective) ((congrArg (MvPolynomial.IsHomogeneous · _) (hQ' i)).mpr ((hQ i).C_mul _)))⟩
  have w330112 : w464112.w703714 s H (-ν) :=
    ⟨sh.w739279.1, sh.w739279.2.1, fun i => by rw [sh.w739279.2.2, dotProduct_neg]; ring⟩
  refine ⟨s, l, H, -ν, N₀, K, W, .refl _, w330112, v0, le, w862949, fun p hp q => w033666 p hp fun z => q (z.trans w490815), fun _ =>
    ⟨⟨w413455, (hE _ (.inl rfl)).1, n0, fun f q e => congrArg (algebraMap w340002 T.F) (Subtype.ext ((hj _).trans e.symm))⟩,
      fun i => ⟨?_, ?_, w343697 i, A i, hA i, dvd_mul_right _ _⟩, fun B p i z => ⟨2, M (B, i), b' (B, i), ?_⟩,
      fun i => ⟨w358612 i, w087246 i, w105579 i, fun _ _ => rfl, fun κ' h => e2 i N₀ n0 (w269817 i).2.1 κ' _ h fun e => (w994966 i e).1⟩,
      fun i p e hp e0 F _ _ _ x h => ?_, fun i y e h => ?_, fun i y e₀ w h w661122 w579066 => ?_, fun i i' d α h => ?_⟩⟩
  · rw [w132972, wf, show W.i i = ε _ from rfl, ε.symm_apply_apply, ← Function.comp_assoc, ε.symm.surjective.range_comp]
    exact (R i).2.2.2.2 _ (u0 i)
  · rw [w132972]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') (pow_ne_zero _ ((map_ne_zero T.φ).1 (hδ _ _ _ (a i).hu.1 ▸ div_ne_zero
      (w726514 (u0 i)) (pow_ne_zero _ (w726514 ((w206807 (a i).tov204123).2.choose_spec.2.2.2 (u0 i)))))))
  · have := congrArg (δ (ε.symm i)) (hb (B, i) p)
    rw [map_pow, map_prod, Finset.prod_insert_of_eq_one_if_notMem (f := fun l => δ (ε.symm i) (m.z (ε.symm l)))
      fun _ => (congrFun (wf i) i).symm.trans (div_self z)] at this
    simp only [w574703, map_mul, w413722, hb', MvPolynomial.aeval_C, map_natCast]
    rw [wf]
    refine (congrArg _ this).trans ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
  · have := Fact.mk hp
    obtain ⟨R₁, _, ι, g, y, h1, h2, h3, h4⟩ := w694113 i p e hp (fun z => ((un i).map x).ne_zero ((map_natCast x _).trans
      ((CharP.cast_eq_zero_iff F p _).2 (z.trans (w269817 i).2.2)))) e0 F (x.comp (Subring.inclusion (R i).2.1)) fun f => h _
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

end w581521.w704916.w771673
