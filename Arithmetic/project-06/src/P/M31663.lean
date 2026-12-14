module
public import P.M94702
public import P.M33117
public import P.M73365
public import P.M09565
public import P.M61010
public import P.M94646
public import P.M87089
public import P.M64237
public import P.M13376

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w867084 (hU : w778656) (w467323 : w113605) (w703352 : w293809)
    (hF : w513139) (w039027 : w057576) (w931672 : w066765)
    (w350212 : w039463) (w769049 : w341627) (w720662 : w032589) (w143018 : w786731)
    (w513829 : w871048) (w065034 : w207341) (w210011 : w205310) : w329416 := by
  intro K _ _ W₁ W₂ σ₀ p _ hΔ₁ w214667 hp
  obtain ⟨W, rfl, rfl⟩ : ∃ W : Fin 2 → WeierstrassCurve K, W 0 = W₁ ∧ W 1 = W₂ :=
    ⟨![W₁, W₂], rfl, rfl⟩
  have hW : ∀ i, (W i).Δ ≠ 0 := Fin.forall_fin_two.2 ⟨hΔ₁, w214667⟩
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L, _, _, _, _, _, ι, rfl, ⟨ζ, hζ⟩, w721131⟩ :=
    w945790 hU w467323 w703352 K W hW σ₀ p hp3
  have hV : ∀ i, ((W i).map (ι.comp (algebraMap K L))).Δ ≠ 0 := fun i => by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 (hW i)
  choose w483687 w382967 hc using fun (V : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) =>
    w963544 hU w467323 V hV p
  choose e he using fun i : Fin 2 => w414289 (W i) ι p (w382967 _ (hV i))
    (hc _ (hV i)).2.2.1 (hc _ (hV i)).2.2.2.1 (w721131 i)
  let τ : Fin 2 → ℍ := fun i => ⟨(w483687 _ (hV i)).ω₁ / (w483687 _ (hV i)).ω₂, (hc _ (hV i)).2.1⟩
  have w637320 : IsPrimitiveRoot ζ p := by
    have h1 : IsPrimitiveRoot (w996617 p) p := by
      have h := ZMod.stdAddChar_coe (N := p) 1
      simp only [Int.cast_one, mul_one] at h
      rw [w996617, h]
      exact Complex.isPrimitiveRoot_exp p (NeZero.ne p)
    rw [← hζ] at h1
    exact h1.of_map_of_injective ι.injective
  have hcyc : ∀ x ∈ w012249 p, x ∈ ι.fieldRange := by
    intro x hx
    have hle : w012249 p ≤ ι.fieldRange.toSubring :=
      Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨ζ, hζ⟩)
    exact hle hx
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι, ζ, W,
    e, τ, rfl, rfl, w637320, rfl, ?_, fun i => ⟨(he i).2.1, (he i).2.2⟩, ?_, ?_, ?_⟩
  · intro w254759
    have key : ∀ (V V' : WeierstrassCurve ℂ) (hV : V.Δ ≠ 0) (hV' : V'.Δ ≠ 0), V = V' →
        w483687 V hV = w483687 V' hV' ∧ ∀ v, (w382967 V hV v).xRep 0 = (w382967 V' hV' v).xRep 0 := by
      rintro V _ hV hV' rfl
      exact ⟨rfl, fun _ => rfl⟩
    have hk := key _ _ (hV 0) (hV 1) (by rw [w254759])
    refine ⟨UpperHalfPlane.ext ?_, fun v => ι.injective ?_⟩
    · change (w483687 _ (hV 0)).ω₁ / (w483687 _ (hV 0)).ω₂ = (w483687 _ (hV 1)).ω₁ / (w483687 _ (hV 1)).ω₂
      rw [hk.1]
    · rw [(he 0).1, (he 1).1]
      exact hk.2 v
  · intro i
    refine ⟨w483687 _ (hV i), (hc _ (hV i)).1, rfl, fun v w573381 => ?_⟩
    rw [(he i).1 v, (hc _ (hV i)).2.2.2.2 v w573381, WeierstrassCurve.map_b₂]
    rfl
  · intro σ i M hM
    exact w458393 w039027 w703352 (W i) (hW i) p hp3 (e i) ⟨(he i).2.1, (he i).2.2⟩ ζ
      w637320 σ M hM
  · intro t N A r b β n m R hL ψ hψ
    have hj : ∀ i, w949631 (τ i) = ι (algebraMap K L (w420111 (W i))) := by
      intro i
      obtain ⟨h2, h3⟩ := (hc _ (hV i)).1
      have hd : (W i).Δ = ((W i).c₄ ^ 3 - (W i).c₆ ^ 2) / 1728 := by
        rw [eq_div_iff (by norm_num), mul_comm]
        exact (W i).c_relation
      rw [w068197 w065034 (w483687 _ (hV i)) (τ i) rfl, h2, h3, WeierstrassCurve.map_c₄,
        WeierstrassCurve.map_c₆, w420111, hd]
      simp only [RingHom.comp_apply, map_div₀, map_sub, map_pow, map_ofNat]
      ring
    have hw : ∀ i k (v : Fin 2 → ZMod p), v ≠ 0 → w709496 k p v (τ i) ∈ ι.fieldRange := by
      intro i k v w573381
      obtain ⟨h0, h1, h2⟩ := w811322 p (w483687 _ (hV i)) (τ i) rfl v
      obtain ⟨hg2, hg3⟩ := (hc _ (hV i)).1
      obtain ⟨a, ha⟩ : ∃ a : L, 12 * (w483687 _ (hV i)).g₂ = ι a :=
        ⟨algebraMap K L (W i).c₄, by rw [hg2, WeierstrassCurve.map_c₄, RingHom.comp_apply]; ring⟩
      obtain ⟨c, hc'⟩ : ∃ c : L, 216 * (w483687 _ (hV i)).g₃ = ι c :=
        ⟨algebraMap K L (W i).c₆, by rw [hg3, WeierstrassCurve.map_c₆, RingHom.comp_apply]; ring⟩
      obtain ⟨x, hx⟩ : ∃ x : L,
          (w483687 _ (hV i)).weierstrassP (w807012 p (w483687 _ (hV i)) v) = ι x := by
        refine ⟨(e i v).xRep 0 + algebraMap K L (W i).b₂ / 12, ?_⟩
        rw [map_add, map_div₀, map_ofNat, (he i).1 v, (hc _ (hV i)).2.2.2.2 v w573381,
          WeierstrassCurve.map_b₂, RingHom.comp_apply]
        ring
      fin_cases k
      · change w709496 0 p v (τ i) ∈ _
        rw [h0, ha, hc', hx]
        exact ⟨a * c * x / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change w709496 1 p v (τ i) ∈ _
        rw [h1, ha, hc', hx]
        exact ⟨a ^ 2 * x ^ 2 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
      · change w709496 2 p v (τ i) ∈ _
        rw [h2, ha, hc', hx]
        exact ⟨c * x ^ 3 / ((a ^ 3 - c ^ 2) / 1728), by simp [map_ofNat ι 1728]⟩
    have hb : ∀ i (k : Fin r), b k (τ i) ∈ ι.fieldRange := fun i k =>
      w076961.w969518 w350212 w931672 w769049 w720662 w143018 w513829 w065034 hF ι hp hcyc (τ i)
        ⟨_, (hj i).symm⟩ (hw i) hL k
    have hR : R ψ (τ 0) (τ 1) ∈ ι.fieldRange := by
      have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
      rw [eq_div_of_mul_eq hn ((mul_comm _ _).trans (hL.tensor ψ (τ 0) (τ 1) hψ))]
      refine Subfield.div_mem _ (Subfield.sum_mem _ fun k _ => Subfield.sum_mem _ fun k' _ =>
        Subfield.mul_mem _ (Subfield.mul_mem _ (hcyc _ (m ψ k k').2) (hb 0 k)) (hb 1 k')) ?_
      exact ⟨n, map_natCast ι n⟩
    obtain ⟨ρ, hρ⟩ := hR
    let θ : w012249 p →+* L := (ι.rangeRestrictFieldEquiv.symm : ι.fieldRange →+* L).comp
      ((w012249 p).subtype.codRestrict ι.fieldRange fun x => hcyc x x.2)
    have hθ : ∀ x, ι (θ x) = x := fun x => ι.rangeRestrictFieldEquiv_apply_symm_apply _
    refine ⟨ρ, hρ, fun w => ?_, fun σ => ?_⟩
    · exact w076961.w760587 w210011 ι θ hθ hL (τ 0) (τ 1) _ _ (hj 0).symm (hj 1).symm
        ψ hψ ρ hρ w
    · exact w076961.w931424 w350212 w931672 w513829 ι hcyc hL (τ 0) (τ 1) (fun k => ⟨hb 0 k, hb 1 k⟩)
        _ _ (hj 0).symm (hj 1).symm ψ hψ ρ hρ σ

end w387988
