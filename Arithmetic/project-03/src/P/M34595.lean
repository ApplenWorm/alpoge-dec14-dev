module

public import P.M29338

@[expose] public section

namespace w439130.w611278.v160468

open MvPolynomial

private lemma w394265 {k : Type} [Field k] (𝒮 : w192698 k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.w044060) ^ 𝒮.rank * ((t : k) ^ 𝒮.w341637) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.w463037) ^ p * ((t : k) ^ 𝒮.w552726) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.v668546 p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, w192698.v668546]
  congr 1
  push_cast
  ring

theorem w943411 : w291636 := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.w335355.injective p
  obtain ⟨δ₀, w287526, w831080, hδ₀, hfr, w724196⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.w927926 ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.w920673 f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', w472162, w107972, w694793⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.w335355 𝒜.w290419
    (𝒜.w049599 t).tow556910 (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v w573381 => by rw [(𝒜.w049599 t).w825704 d v w573381, hunit]) hϖ
  have w000881 := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.w335355 𝒜.gen.w335355 (𝒜.w049599 t).tow556910
    𝒜.gen.w823243 𝒜.gen.w823243 _ _ _ _ (𝒜.gen.w802952 f) δ₀ (w287526 f) (w831080 f) δ' ϖ l.1 l.2
    𝒜.gen.w903289 (𝒜.w049599 t).compatible hδ₀ (hfr f) w472162 w694793
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.w270233 (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.w049599 t).w621966 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.w049599 t).w830426
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.w270233 (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.w049599 t).w640002]
    · simp [w107972 _ (𝒜.w028762 f i), 𝒜.gen.w698718, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from w724196 l f, w000881, (𝒜.w049599 t).w524762,
    𝒜.gen.w698718, (𝒜.w049599 t).w640002,
    (𝒜.w049599 t).w375310 _ _ (𝒮.w382180 f), map_smul,
    Algebra.smul_def, ← w394265]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end w439130.w611278.v160468
