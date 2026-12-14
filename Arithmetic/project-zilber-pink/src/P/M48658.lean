import P.M43630
import P.M65558
import P.M84747

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w777801
open E (w870640)
open scoped IntermediateField
variable {F L : w870640} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem w130735 [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, w822690 F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (w810138.F.w774639 w810138.F.w094303 F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := w209888.w119390.w800825 F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem w015971 (a : w822690 L σ τ) (b : w822690 F σ τ) : w822690 (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem w104928 (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem w179216 (c : Lie.w296332 L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (w010263 : θ ≠ 0) (st : star θ = -θ)
    (w412269 : w822690 F σ (.refl ℂ)) (k : σ θ = θ) : w822690 L σ (.refl ℂ) := fun z hz => by
  have w965372 : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := w412269 _ (r _ (add_mem hz w965372) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := w412269 _ (r _ (mul_mem (sub_mem hz w965372) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' w010263, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem w122386 (c : Lie.w296332 L) (t : w062698 F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have w010263 : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine w130735 fun σ w412269 => ?_
  have k : σ (_ * _) = _ * _ := w412269 _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact w015971 (w179216 c r m' w010263 st w412269 k) w412269 z m
  have w721150 : w822690 F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (w412269 x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := w015971 (w179216 c r m' w010263 st w721150 ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) w721150 z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem w579732 (c : Lie.w296332 L) (t : w062698 F) : Lie.w296332 (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨w104928 (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      w015971 (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end w581521.w608183.w777801
