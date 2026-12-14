module
public import P.M35400
public import P.M21928
public import P.M18542
import P.M69934

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w711531
open w904492 v747052 w322504
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem w225551 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (v089970 W t) ⊤ := by
  classical
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (v089970 W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [w830422, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [w830422, t, L, Finset.sum_apply]

theorem w851346 {M : v747052.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.v361912 fun _ => S).1 ∧ x ∈ (Sub.v663963 _ (Sub.v361912 fun _ => T)).1 ↔ _
  refine and_congr Sub.v089462 (Sub.v205885.trans (Sub.v089462.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : w322504.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def w943324 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem w946627 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => v089970 M.W (w943324 ι t) z ((i, q.1), q.2)) = v089970 M.W t fun j => z (i, j) := by
  funext q
  simp only [w830422, w943324, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem w893910 {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem w808528 {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : v089970 W a x = 0) :
    x = 0 := by
  rw [← v834731 (R := K) x, ← h, ← w240270, hx, map_zero]

theorem w393742 (h : s * t = 1) (A : M.Sub ι) {T : (M.tov747052.v440608 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((w476076 κ A).w668941 T) = (Sub.v361912 fun _ : ρ => A).map (w943324 ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := w851346.1 (w799330.1 hy)
    choose z _ hz using fun i =>
      Sub.v501117.1 (hT ▸ (w799330.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.v089462.2 fun j => ?_, funext fun p => ?_⟩
    · convert w893910 (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => w290976.1 (hc q.1) q.2
      rw [← v834731 (R := K) (z _), ← h, ← w240270, hz]; rfl
    · exact congrFun ((w946627 t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine w799330.2 (w851346.2 ⟨fun m => w290976.2 fun k => ?_, fun i => ?_⟩)
    · convert w893910 (t (m, k)) fun j => Sub.v089462.1 hz j using 1
      exact funext fun i => congrFun (w946627 t z i) (m, k)
    · have : (fun q : μ × κ => v089970 M.W (w943324 ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (w946627 t z i).symm⟩
      exact w799330.1 this

theorem w660432 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    w553964 (M := M) (Sub.v361912 fun _ : ρ => A) = Fintype.card ρ * w553964 A := by
  simp [w476142]

theorem w395118 (t : Matrix μ ι K) (h : ∀ x, v089970 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    w553964 (M := M) (A.map t) = w553964 A := by
  have e : Sub.v663963 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.v860310, Sub.v205885] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [w361357 t A, e, inf_bot_eq, w629957, add_zero]

theorem w550316 (h : s * t = 1) (A : M.Sub ι) {T : (M.tov747052.v440608 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    w553964 (M := M) (flat ((w476076 κ A).w668941 T)) = Fintype.card ρ * w553964 A := by
  rw [w393742 h A hT, w395118 _ (fun z hz => funext fun p => congrFun (w808528 h _
    ((w946627 t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), w660432]

theorem w852187 (h : s * t = 1) : w553964 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.v296260 := by
  rw [w395118 t (w808528 h) ⊤, w038050]

def w284285 (M : w322504.{0} K) : w322504.{0} K := (M.v440608 (Fin 2)).v746314 (1 / 2) (by norm_num)

theorem w909077 (A : (M.tov747052.v440608 (Fin 2)).Sub ι) : w553964 (M := w284285 M) A = w553964 (M := M) (flat A) / 2 :=
  (w744236 (M.v440608 (Fin 2)) (1 / 2) _ A).trans (by rw [w093861]; push_cast; ring)

def w987627 (M : w322504.{0} K) : M.tov747052.Hom (w284285 M).tov747052 := w034649 M.tov747052 (Fin 2)

theorem w056045 (A : M.Sub ι) : w553964 (M := w284285 M) ((w987627 M).app ι A) = w553964 A := by
  refine (w909077 (M := M) ((w987627 M).app ι A)).trans ?_
  show w553964 (flat (w476076 (Fin 2) A)) / 2 = _
  simp [w575722, w660432]

theorem w584002 (hM : M.v296260 = 1) {𝒰 : Set ((w284285 M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.v240138 (f.compLeft (Fin 2))) :
    Indep (Set.range ((w987627 M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := w718762 (w987627 M) (𝒱 := Set.univ) (𝒰 := Set.range ((w987627 M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := w225551 (flat T).1 fun f x hx =>
    v968609.w050415 (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [w056045, w909077 (M := M) T, w909077 (M := M) (((w987627 M).app ι' A).w668941 T)]
  change w553964 (flat ((w476076 (Fin 2) A).w668941 T)) / 2 = _
  rw [w550316 hst A hT', hT', w852187 hst, hM]; ring
end w357961.w080701.w711531
