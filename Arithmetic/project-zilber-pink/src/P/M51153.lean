import P.M32103
import P.M39966

set_option autoImplicit false
noncomputable section
namespace w581521.w293723
open NumberField E.w628956 UniformSpace
namespace w628956
variable (p : ℕ) [hp : Fact p.Prime]
def co : PadicAlgCl p →+* ℂ_[p] := Completion.coeRingHom
theorem w837894 (a : PadicAlgCl p) : ‖co p a‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem v279909 : DenseRange (co p) := Completion.denseRange_coe
open Cardinal in
theorem v939934 : Nonempty (ℂ ≃+* ℂ_[p]) := by
  obtain ⟨j⟩ := w332316 p
  have h : #(PadicAlgCl p) = 𝔠 := (mk_congr j.toEquiv).symm.trans mk_complex
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm (h.ge.trans (mk_le_of_injective (co p).injective)) ?_)))
  choose f hf hf' using fun x => mem_closure_iff_seq_limit.1 (v279909 p x)
  choose g hg using hf
  refine (mk_le_of_injective (f := g) fun x y e => tendsto_nhds_unique (hf' x) ?_).trans (by simp [h])
  rw [show f x = f y from funext fun n => by rw [← hg, ← hg, e]]
  exact hf' y
theorem ext (φ : Gal(PadicAlgCl p/ℚ_[p])) (hφ : ∀ a, ‖a‖ ≤ 1 → ‖φ a - a ^ p‖ < 1) : ∃ Φ : ℂ_[p] ≃+* ℂ_[p],
    (∀ a, Φ (co p a) = co p (φ a)) ∧ (∀ a, ‖Φ a‖ = ‖a‖) ∧ ∀ a, ‖a‖ ≤ 1 → ‖Φ a - a ^ p‖ < 1 := by
  have hc : ∀ g : Gal(PadicAlgCl p/ℚ_[p]), UniformContinuous g := fun g =>
    (AddMonoidHomClass.isometry_of_norm g (w440391 p g)).uniformContinuous
  let Φ : ℂ_[p] ≃+* ℂ_[p] := Completion.mapRingEquiv φ.toRingEquiv (hc φ).continuous (hc φ.symm).continuous
  have h1 : ∀ a, Φ (co p a) = co p (φ a) := Completion.map_coe (hc φ)
  have h2 : ∀ a, ‖Φ a‖ = ‖a‖ := fun a => (v279909 p).induction_on a
    (isClosed_eq (continuous_norm.comp Completion.continuous_map) continuous_norm) fun a => by rw [h1, w837894, w837894, w440391]
  refine ⟨Φ, h1, h2, fun a ha => ?_⟩
  obtain ⟨b, hb⟩ := (v279909 p).exists_dist_lt a one_pos
  rw [dist_eq_norm] at hb
  have h3 : ‖co p b‖ ≤ 1 := by
    rw [show co p b = a + -(a - co p b) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ((norm_neg _).trans_le hb.le))
  have h4 : ‖a ^ p - co p b ^ p‖ < 1 := (v269580 (w311962 ℂ_[p]).subtype fun a => a.2).mem_of_dvd
    (sub_dvd_pow_sub_pow (⟨a, ha⟩ : w311962 ℂ_[p]) ⟨_, h3⟩ p) hb
  refine w881442 (c := co p b ^ p) (w881442 (c := Φ (co p b)) (by rwa [← map_sub, h2]) ?_) h4
  rw [h1, ← map_pow, ← map_sub, w837894, norm_sub_rev]
  exact hφ b (w837894 p b ▸ h3)
end w628956

open w628956 in
theorem w031609 : w435401 := by
  intro K L _ _ _ _ _ _ τ σ p Q hp hd hQ hn hf
  haveI := Fact.mk hp
  have h0 : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have h1 : (p : 𝓞 L) ∈ Q := map_natCast (algebraMap (𝓞 K) (𝓞 L)) p ▸ Ideal.mem_comap.1 (hn ▸ Ideal.absNorm_mem (Q.under (𝓞 K)))
  have h2 : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = p := (Submodule.cardQuot_apply _).symm.trans hn
  obtain ⟨ι, hι⟩ := w513030 (Ω := PadicAlgCl p) hp (by simpa using (w268076 p p).2 dvd_rfl) hQ h1
  obtain ⟨φ, hφ⟩ := w738226 p
  obtain ⟨Φ, hΦ, w893981, w279373⟩ := ext p φ hφ
  obtain ⟨j, hj⟩ : ∃ j : ℂ ≃+* ℂ_[p], ∀ a, j (τ a) = co p (ι a) := by
    obtain ⟨j⟩ := v939934 p
    haveI : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
    obtain ⟨s, hs⟩ := (w810138.F.w094303 τ.fieldRange τ.rangeRestrictFieldEquiv.surjective.countable).1
      ((j.symm.toRingHom.comp ((co p).comp ι.toRingHom)).comp τ.rangeRestrictFieldEquiv.symm.toRingHom)
    exact ⟨s.trans j, fun a => (congrArg j (hs (τ.rangeRestrictFieldEquiv a))).trans ((j.apply_symm_apply _).trans
      (congrArg (fun x => co p (ι x)) (τ.rangeRestrictFieldEquiv.symm_apply_apply a)))⟩
  have h3 : ∀ a, φ (ι a) = ι (σ a) := DFunLike.congr_fun (w352259 (ι := (φ.toRingEquiv.toRingHom.comp ι.toRingHom).toRatAlgHom)
    (ι' := (ι.toRingHom.comp σ.toRingEquiv.toRingHom).toRatAlgHom) (fun a => w881442 (hφ _ (w914569 ι a)) (by
      have := (hι _).2 (hf a)
      rw [h2, RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_pow, map_pow] at this
      exact this)) ((w268076 p _).not.2 hd))
  have h4 : ∀ (g : Gal(PadicAlgCl p/ℚ_[p])) a, g (ι (algebraMap K L a)) = ι (algebraMap K L a) := fun g =>
    DFunLike.congr_fun (w352259 (ι := (g.toRingEquiv.toRingHom.comp (ι.toRingHom.comp (algebraMap K L))).toRatAlgHom)
      (ι' := (ι.toRingHom.comp (algebraMap K L)).toRatAlgHom) (fun a => by
        haveI := Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top (algebraMap (𝓞 K) (𝓞 L)) hQ.ne_top)
        obtain ⟨m, hm⟩ := mem_zmultiples_of_prime_card h2 (g' := Ideal.Quotient.mk _ a) one_ne_zero
        have := (hι _).2 (Ideal.mem_comap.1 (Ideal.Quotient.eq.1 (hm.symm.trans ((zsmul_one m).trans (map_intCast _ m).symm))))
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_sub, map_intCast, map_intCast, map_intCast] at this
        exact w881442 (c := m) (by rw [← map_intCast g m]; exact ((congrArg norm (map_sub g _ _).symm).trans
          (w440391 p g _)).trans_lt this) this)
      ((w268076 p _).not.2 fun e => hd (e.trans (discr_dvd_discr K L))))
  refine ⟨⟨(NormedField.toAbsoluteValue _).comp (f := j.toRingHom) j.injective, j.trans (Φ.trans j.symm),
    fun a b => ?_, ⟨hp, (congrArg norm ((map_natCast j p).trans (map_natCast (co p) p).symm)).trans ((w837894 p _).trans h0)⟩,
    fun a => ⟨?_, fun h => ?_⟩⟩, ⟨inferInstance, j, fun _ => rfl⟩, fun a => ?_, fun a => ?_,
    fun a ε hε => ?_⟩
  · exact (congrArg norm (map_add j a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
  · exact (congrArg norm (j.apply_symm_apply _)).trans (w893981 _)
  · show ‖j (j.symm (Φ (j a)) - a ^ p)‖ < 1
    rw [map_sub, map_pow, j.apply_symm_apply]
    exact w279373 _ h
  · show j.symm (Φ (j (τ a))) = _
    rw [hj, hΦ, h3, ← hj, j.symm_apply_apply]
  · show ‖j (τ a)‖ < 1 ↔ _
    rw [hj, w837894, hι]
  · obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) _).2 fun g => h4 g a
    obtain ⟨q, hq⟩ := Padic.rat_dense p y hε
    refine ⟨q, show ‖j (_ - q)‖ < ε from ?_⟩
    rwa [map_sub, hj, ← hy, map_ratCast, ← map_ratCast (co p), ← map_sub, w837894, ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, norm_algebraMap']

end w581521.w293723
