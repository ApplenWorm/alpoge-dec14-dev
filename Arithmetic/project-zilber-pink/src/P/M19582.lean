module
public import P.M28137
public import P.M62496
import P.M66337

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem v138230 (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem w453686 (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  w359544.v598742 hw T

theorem w574760 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := w359544.w206758 hw Finset.univ T hT
  rw [w359544.w412669, Finset.card_univ] at h
  rwa [div_le_iff₀ (v138230 hw), mul_comm]

theorem v708517 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := w359544.w097610 hw Finset.univ T hT
  rw [w359544.w412669, Finset.card_univ] at h
  rwa [le_div_iff₀ (v138230 hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def v952861 (v : v973332 dep) : v973332 dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem v129398 (v : v973332 dep) : v952861 (v952861 v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [v952861, Prod.mk.injEq, true_and]; omega)

private theorem w509001 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem w880931 (ω : ι → ℝ) (v : v973332 dep) :
    ω (v952861 v).1.1 / (p : ℝ) ^ (v952861 v).1.2 = ω v.1.1 * w269440 p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [v952861, w269440, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem w291352 (ω : ι → ℝ) (a : v174850 dep) :
    w935783 p ω (a.mapDomain v952861) = v957260 p ω a := by
  rw [w935783, w509001, v957260, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [w880931]

omit [Fintype ι] [DecidableEq ι] in
private theorem w597985 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : v174850 dep | P (v957260 p ω a) (v957260 p ω' a)}.ncard =
      {a : v174850 dep | P (w935783 p ω a) (w935783 p ω' a)}.ncard := by
  have hff : ∀ a : v174850 dep, (a.mapDomain v952861).mapDomain v952861 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show v952861 ∘ v952861 = id from funext v129398, Finsupp.mapDomain_id]
  have e : {a : v174850 dep | P (v957260 p ω a) (v957260 p ω' a)} =
      (·.mapDomain v952861) ⁻¹' {a | P (w935783 p ω a) (w935783 p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, w291352]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem w445663 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem w402875 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem w669417 (N : ℝ) : {a : v174850 dep | v957260 p 1 a < N}.Finite :=
  (w563870 (p := p) N).subset fun _ (ha : v957260 p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem w186288 (N : ℝ) (M : Submodule K (v129527 K dep)) :
    Module.finrank K ↥(w722469 p dep K N ⊓ M) + Module.finrank K (w181772 p dep K N M) =
      Module.finrank K (w722469 p dep K N) := by
  have hc : M.comap (w722469 p dep K N).subtype = (w722469 p dep K N ⊓ M).comap (w722469 p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [w181772, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (w722469 p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem w492037 {N : ℝ} {M : Submodule K (v129527 K dep)} {s : Set (v174850 dep)}
    (h : Module.finrank K ↥(w722469 p dep K N ⊓ M) =
      Module.finrank K ↥(w722469 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (w181772 p dep K N M) = ({a : v174850 dep | v957260 p 1 a < N} \ s).ncard := by
  have h1 := w186288 (p := p) N M
  have h2 : Module.finrank K ↥(w722469 p dep K N) = {a : v174850 dep | v957260 p 1 a < N}.ncard :=
    w445663 _
  have h3 : Module.finrank K ↥(w722469 p dep K N ⊓ restrictSupport K s) =
      ({a : v174850 dep | v957260 p 1 a < N} ∩ s).ncard := by
    rw [w722469, w240864, w402875, w445663]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : v174850 dep | v957260 p 1 a < N} s
    (w669417 N)
  omega

private theorem w598755 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem w073894 (N : ℝ) (y : w300491 p ι K) (M : Submodule K (v129527 K dep)) :
    Module.finrank K ↥(w722469 p dep K N ⊓ M.comap (v159054 dep K y).toLinearMap) =
      Module.finrank K ↥(w722469 p dep K N ⊓ M) := by
  have h1 : ∀ z : w300491 p ι K, ∀ Q, v159054 dep K z (v159054 dep K (-z) Q) = Q := fun z Q => by
    rw [← w150186, add_neg_cancel, w540329, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine w598755 (g := (v159054 dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => w987774 hnn y) (fun _ => w987774 hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem w037506 (N : ℝ) :
    Module.finrank K (w240864 p dep K 1 N) = {a : v174850 dep | v957260 p 1 a < N}.ncard :=
  w445663 _

theorem w155689 (N : ℝ) :
    Module.finrank K (w461399 p dep K N) = {a : v174850 dep | w935783 p 1 a < N}.ncard := by
  rw [show Module.finrank K (w461399 p dep K N) = Module.finrank K (w722469 p dep K N) from
    Subspace.dual_finrank_eq, w722469, w037506]
  exact w597985 1 1 fun x _ => x < N

theorem w143246 (N : ℝ) (y : w300491 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (w181772 p dep K N (w084218 dep K y ω θ)) =
      {a : v174850 dep | w935783 p 1 a < N ∧ w935783 p ω a ≤ θ}.ncard := by
  rw [w492037 (M := w084218 dep K y ω θ) (s := {a | θ < v957260 p ω a})
    (w073894 N y (w518310 p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (w597985 1 ω fun x z => x < N ∧ z ≤ θ)

theorem w213596 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (w181772 p dep K N (w240864 p dep K τ γ)) =
      {a : v174850 dep | w935783 p 1 a < N ∧ γ ≤ w935783 p τ a}.ncard := by
  rw [w492037 (M := w240864 p dep K τ γ) (s := {a | v957260 p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (w597985 1 τ fun x z => x < N ∧ γ ≤ z)

theorem w250562 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (v973332 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (v973332 dep) * Module.finrank K (w461399 p dep K N) ≤
      Module.finrank K (w240864 p dep K 1 (θ * N)) := by
  set w : v973332 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * w269440 p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using w267481 (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using w300495 (p := p) v
  have hA : (Module.finrank K (w461399 p dep K N) : ℝ) ≤
      {a : v174850 dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (w461399 p dep K N) = Module.finrank K (w722469 p dep K N) from
      Subspace.dual_finrank_eq, w722469, w037506]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : v957260 p 1 a < N) => ha.le)
      (w453686 hw N)
  rw [w037506]
  set b := Fintype.card (v973332 dep)
  have hc := (v138230 hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (v708517 hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := w574760 hw (mul_pos hθ hN)

end w357961.w560388.w846893
