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

theorem w453686 (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  w359544.v598742 hw T

theorem w574760 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := w359544.w206758 hw Finset.univ T hT
  rw [w359544.w412669, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem v708517 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := w359544.w097610 hw Finset.univ T hT
  rw [w359544.w412669, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def v952861 (v : v973332 dep) : v973332 dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem v129398 (v : v973332 dep) : v952861 (v952861 v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem w509001 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem w291352 (ω : ι → ℝ) (a : v174850 dep) : w935783 p ω (a.mapDomain v952861) = v957260 p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (w509001 _ v952861 a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have w573381 : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [w573381, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem w597985 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : v174850 dep | P (v957260 p ω a) (v957260 p ω' a)}.ncard = {a : v174850 dep | P (w935783 p ω a) (w935783 p ω' a)}.ncard := by
  have hinv : ∀ a : v174850 dep, (a.mapDomain v952861).mapDomain v952861 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (v952861 ∘ v952861 : v973332 dep → v973332 dep) = id from funext v129398, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain v952861) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, w291352] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain v952861, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← w291352, hinv] using hb

private theorem w445663 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem w402875 {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem w669417 (N : ℝ) : {a : v174850 dep | v957260 p 1 a < N}.Finite :=
  (w563870 (p := p) N).subset fun a (ha : v957260 p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem w186288 (N : ℝ) (M : Submodule K (v129527 K dep)) :
    Module.finrank K ↥(w722469 p dep K N ⊓ M) + Module.finrank K (w181772 p dep K N M) = Module.finrank K (w722469 p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem w492037 {N : ℝ} {M : Submodule K (v129527 K dep)} {s : Set (v174850 dep)}
    (h : Module.finrank K ↥(w722469 p dep K N ⊓ M) = Module.finrank K ↥(w722469 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (w181772 p dep K N M) = ({a : v174850 dep | v957260 p 1 a < N} \ s).ncard := by
  have h₁ := w186288 (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (w669417 (p := p) (dep := dep) N)
  have h₃ : w722469 p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : v174850 dep | v957260 p 1 a < N} ∩ s) :=
    w402875 _ _
  have h₄ : Module.finrank K (w722469 p dep K N) = {a : v174850 dep | v957260 p 1 a < N}.ncard := w445663 _
  rw [h, h₃, h₄, w445663] at h₁
  omega

private theorem w598755 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem w073894 (N : ℝ) (y : w300491 p ι K) (M : Submodule K (v129527 K dep)) :
    Module.finrank K ↥(w722469 p dep K N ⊓ M.comap (v159054 dep K y).toLinearMap) = Module.finrank K ↥(w722469 p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : w300491 p ι K), z + z' = 0 → ∀ Q, v159054 dep K z (v159054 dep K z' Q) = Q := fun z z' h Q => by
    rw [← w150186, h, w540329, AlgHom.id_apply]
  exact w598755 (g := (v159054 dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => w987774 (fun _ => zero_le_one) y)
    (fun _ => w987774 (fun _ => zero_le_one) (-y)) M

theorem w037506 (N : ℝ) :
    Module.finrank K (w240864 p dep K 1 N) = {a : v174850 dep | v957260 p 1 a < N}.ncard :=
  w445663 _

theorem w155689 (N : ℝ) :
    Module.finrank K (w461399 p dep K N) = {a : v174850 dep | w935783 p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, w037506]
  exact w597985 1 1 fun x _ => x < N

theorem w143246 (N : ℝ) (y : w300491 p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (w181772 p dep K N (w084218 dep K y ω θ)) =
      {a : v174850 dep | w935783 p 1 a < N ∧ w935783 p ω a ≤ θ}.ncard := by
  refine (w492037 (s := {a | θ < v957260 p ω a}) (w073894 N y _)).trans ?_
  rw [← w597985 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem w213596 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (w181772 p dep K N (w240864 p dep K τ γ)) =
      {a : v174850 dep | w935783 p 1 a < N ∧ γ ≤ w935783 p τ a}.ncard := by
  refine (w492037 (s := {a | v957260 p τ a < γ}) rfl).trans ?_
  rw [← w597985 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem w250562 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (v973332 dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (v973332 dep) * Module.finrank K (w461399 p dep K N) ≤
      Module.finrank K (w240864 p dep K 1 (θ * N)) := by
  let w : v973332 dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * w269440 p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (w267481 v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (w300495 v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : v174850 dep | v957260 p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (v973332 dep) / ((Fintype.card (v973332 dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : v174850 dep | v957260 p 1 a < N}.ncard ≤ {a : v174850 dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : v957260 p 1 a < N) => ha.le) (w453686 hw N)
    refine (Nat.cast_le.mpr h₁).trans ((v708517 hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, w037506, w037506]
  refine le_trans ?_ (w574760 hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end w357961.w560388.w846893
