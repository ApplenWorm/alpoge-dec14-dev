import P.M63191
import P.M89826

set_option autoImplicit false
noncomputable section
namespace w581521.v169275.w822690
open w581521.w397618 w581521.w397618.w534253 MulAction

theorem v453658 {G : Type} [Group G] {Γ : Subgroup G} {𝓗 : Set G} {p : ℕ} (hp : p.Prime) (nb : w219439 Γ 𝓗 p) :
    (∀ β ∈ 𝓗, (Γ.comap (MulAut.conj β⁻¹).toMonoidHom).relIndex Γ ≤ p + 1) ∧ ∃ (ι : Type) (_ : Finite ι) (b : ι → G) (K : Subgroup Γ),
      K.Normal ∧ (∀ γ : Γ, (∀ i, (b i)⁻¹ * γ * b i ∈ Γ) → γ ∈ K) ∧ (∀ γ ∈ K, ∀ β ∈ 𝓗, β⁻¹ * γ.1 * β ∈ Γ) ∧ (p ∣ K.index →
        ∀ N : Subgroup Γ, N.Normal → ¬ p ∣ N.index → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ.1 * β' ∈ Γ) := by
  classical
  obtain ⟨h, S, cS, hS⟩ := nb
  let Ω : SubMulAction Γ (G ⧸ Γ) := ⟨QuotientGroup.mk '' 𝓗, by rintro γ _ ⟨β, b, rfl⟩; exact ⟨_, (h β b).2.1 γ γ.2, rfl⟩⟩
  have q : ∀ (γ : Γ) (β β' : G), γ • (β' : G ⧸ Γ) = β ↔ β⁻¹ * γ * β' ∈ Γ := fun γ β β' => by
    rw [eq_comm, mul_assoc]; exact QuotientGroup.eq
  have sub : (Ω : Set (G ⧸ Γ)) ⊆ (S.image (QuotientGroup.mk : G → G ⧸ Γ) : Finset _) := by
    rintro _ ⟨β, b, rfl⟩
    obtain ⟨t, ht, e⟩ := hS β b
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, ht, QuotientGroup.eq.2 e⟩)
  have fin : (Ω : Set (G ⧸ Γ)).Finite := (Finset.finite_toSet _).subset sub
  have c : (Ω : Set (G ⧸ Γ)).ncard ≤ p + 1 :=
    (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le.trans cS)
  haveI : Fintype Ω := fin.fintype
  have c' : Fintype.card Ω ≤ p + 1 := (Nat.card_eq_fintype_card (α := Ω)).symm.trans_le c
  choose b hb w779527 using fun ω : Ω => ω.2
  refine ⟨fun β m => ?_, Ω, inferInstance, b, (toPermHom Γ Ω).ker, inferInstance, fun γ a => Equiv.ext fun ω => Subtype.ext ?_,
    fun γ a β m => (q _ _ _).1 (congrArg Subtype.val (DFunLike.congr_fun a (⟨β, β, m, rfl⟩ : Ω))), fun d N n nd β m β' m' => ?_⟩
  · rw [Subgroup.relIndex, show Subgroup.subgroupOf _ Γ = stabilizer Γ (β : G ⧸ Γ) from Subgroup.ext fun γ => by
      rw [mem_stabilizer_iff, q]; simp [Subgroup.mem_subgroupOf], index_stabilizer]
    exact (Set.ncard_le_ncard (by rintro _ ⟨γ, rfl⟩; exact Ω.smul_mem γ ⟨β, m, rfl⟩) fin).trans c
  · show γ • ω.1 = ω.1
    rw [← w779527 ω, q]; exact a ω
  haveI := Fact.mk hp
  rw [Subgroup.index_ker] at d
  obtain ⟨⟨_, γ, rfl⟩, o⟩ := exists_prime_orderOf_dvd_card' p d
  rw [← Subgroup.orderOf_coe] at o
  have w684781 := N.pow_index_mem γ
  have o' : orderOf (toPermHom Γ Ω (γ ^ N.index)) = p := by
    rw [map_pow, Nat.Coprime.orderOf_pow (by rw [o]; exact (Nat.Prime.coprime_iff_not_dvd hp).2 nd), o]
  generalize γ ^ N.index = g at w684781 o'
  have w093081 := Equiv.Perm.isCycle_of_prime_order (o' ▸ hp : (orderOf (toPermHom Γ Ω g)).Prime)
    (((Finset.card_le_univ _).trans c').trans_lt (by have := hp.two_le; omega))
  have one : ∀ ω ω' : Ω, g • ω = ω → g • ω' = ω' → ω = ω' := fun ω ω' a a' =>
    Finset.card_le_one.1 (show (toPermHom Γ Ω g).supportᶜ.card ≤ 1 by rw [Finset.card_compl, ← w093081.orderOf, o']; omega) ω
      (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a)) ω' (Finset.mem_compl.2 (Equiv.Perm.notMem_support.2 a'))
  have mv : ∀ ω : Ω, ∃ a ∈ N, g • a • ω ≠ a • ω := fun ω => by_contra fun ne => by
    simp only [not_exists, not_and, not_not] at ne
    have f : g • ω = ω := by simpa using ne 1 N.one_mem
    obtain ⟨c, hc, w597550⟩ := (h _ (hb ω)).2.2
    have := one _ _ (ne _ (n.conj_mem' g w684781 ⟨c, hc⟩)) f
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact w597550 ((q ⟨c, hc⟩ _ _).1 (by rw [w779527]; exact congrArg Subtype.val (one _ _ this f)))
  obtain ⟨a, ha, u⟩ := mv ⟨_, β, m, rfl⟩
  obtain ⟨a', ha', u'⟩ := mv ⟨_, β', m', rfl⟩
  obtain ⟨i, e⟩ := w093081.exists_pow_eq u' u
  rw [← map_pow] at e
  refine ⟨a⁻¹ * g ^ i * a', N.mul_mem (N.mul_mem (N.inv_mem ha) (N.pow_mem w684781 i)) ha', (q _ _ _).1 ?_⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff]
  exact congrArg Subtype.val e
theorem w171490 {T : w534253} {m : T.w558391} {V : ValuationSubring ℂ} {γ : T.G} (h : γ ∈ m.Γ) {x : T.X} (a : m.w300491 V x) : m.w300491 V (γ • x) := by
  have : ∀ f ∈ m.A V ⊤, T.ev (γ • x) f = T.ev x f := fun f b => by rw [← T.w231077 γ f x, m.w887954 b γ h]
  simpa only [w558391.w300491, this _ (m.w643224 V _), this _ (m.w583846 V _)] using a
theorem w902978 (w454723 : w681509) (div : w642110) (pf : w682469) : w925875 := fun T m _ V p κ _ _ _ r _ w113447 _ w293067 _ can w115587 𝓗 nb δ hδ s x sq w743629 sl => by
  obtain ⟨w899098, ι, _, b, K, n, w456038, w475049, w303567⟩ := v453658 w113447.1 nb
  obtain ⟨Φ, pb⟩ := (w454723 T).2.2 s δ sq
  obtain ⟨Φ', pb'⟩ := (w454723 T).2.2 s δ⁻¹ sq
  have cr : w230289 m m V p s δ Φ := ⟨⟨can, w113447, w113447, w115587⟩, ⟨pb, sq, w743629⟩, w899098 δ hδ⟩
  have e : (K.map m.Γ.subtype).subgroupOf m.Γ = K := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective K
  have d := div T m m V p s δ Φ x cr sl (K.map m.Γ.subtype) ((T.up _ (m.v566075
    (fun i => m.Γ.map (MulAut.conj (b i)).toMonoidHom) fun i => (T.up _ m.op.1).2.2 _)).1 _ fun γ h => ⟨⟨γ, h.1⟩, w456038 _ fun i => by
      obtain ⟨a, ha, w⟩ := Subgroup.mem_iInf.1 h.2 i
      show (b i)⁻¹ * γ * b i ∈ _
      rw [← w]; simpa [mul_assoc] using ha, rfl⟩) (e.symm ▸ n) (by rintro _ ⟨γ, h, rfl⟩ _; exact w475049 γ h δ hδ)
  rw [Subgroup.relIndex, e] at d
  refine ⟨?_, fun N _ n nd β h β' h' => let ⟨γ, a, c⟩ := w303567 d _ n nd β h β' h'; ⟨γ, a, c⟩⟩
  obtain ⟨γ, -, c⟩ := w303567 d ⊤ inferInstance (by rw [Subgroup.index_top]; exact w113447.1.not_dvd_one) _ (nb.1 δ hδ).1 δ hδ
  refine ⟨Φ, pf T m m V p κ κ r r w113447 w113447 w293067 w293067 s δ Φ s Φ' x _ cr ⟨cr.1, ⟨pb', sq, w743629⟩, w899098 _ (nb.1 δ hδ).1⟩ sl ⟨w171490 c sl.1, ?_⟩⟩
  rw [← mul_smul δ⁻¹, show δ⁻¹ * (δ⁻¹⁻¹ * γ * δ) = γ * δ by group, mul_smul, ← T.w067924]
  exact w171490 γ.2 sl.2

end w581521.v169275.w822690
