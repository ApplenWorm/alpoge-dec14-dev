import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 v084879
open scoped NNReal Matrix

namespace w882203

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem w464516 (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem w059017 (b : Valuation Ω ℝ≥0) :
    w430315 b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [w464516]

theorem w585254 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section w854257

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem w063942 : w092911 (fun (b : w267866 L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, w059017 b.1⟩,
    v752461.v906890, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => w059017 b.1⟩
  intro γ b b' w495259 a
  simp only [w464516]
  exact Finset.sup_congr rfl fun i _ => w495259 (a i)

theorem w621183 (k : w900823) (h : v696127 L t) {ν : w267866 L t → (Fin r → Ω) → ℝ≥0}
    (hν : w092911 ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    w092911 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν w063942).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).w720259 _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have w428092 : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [w428092] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold v687809
  have w181343 : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [w181343, csInf_singleton]
  rfl

end w854257

theorem w328339 (b : Valuation Ω ℝ≥0) (hN : w241710 Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : v885827 b n ⊤) (hl' : v885827 b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (w557112 : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ w553964 (b m'.det) - w553964 (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, w551031⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := v885827.v596929 he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [w551031]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.v558892] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have w681963 : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have w482015 : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have w728137 : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [w482015, Matrix.det_mul, hX', w681963, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have w806463 : m.det ≠ 0 := fun h0 => w557112 (by rw [w728137, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [w728137, map_mul, map_mul, map_mul, map_prod]
    have h1 := w585254 b G hG
    have h2 := w585254 b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 w557112
  have w076920 : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have w211676 : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 w806463
  have h3 := w599189 hpos hle
  rw [w309752 (Finset.prod_ne_zero_iff.2 w076920) w211676, w158415 _ _ w076920] at h3
  linarith

end w882203

theorem w021636 : w180496 := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := w882203.w621183 k.w246212 h hν Ξ
  refine ⟨hA, ((k.w246212.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' w557112
  exact w882203.w328339 b.1 (k.w246212.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) w557112

end w439130.w893729.v024315
