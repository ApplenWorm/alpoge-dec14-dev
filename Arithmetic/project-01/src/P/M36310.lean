import Mathlib
import P.M16618
set_option autoImplicit false

noncomputable section
namespace w230523
open Matrix Complex Cardinal

variable {ι : Type} [Fintype ι]

private lemma w232222 (a b : ℝ) : w221971 (a + b) = w221971 a * w221971 b := by
  unfold w221971; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma w849857 : w221971 0 = 1 := by simp [w221971]

private lemma w056347 (n : ℕ) (t : ℝ) : w221971 (n * t) = w221971 t ^ n := by
  unfold w221971; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma w293253 {t : ℝ} (h : w221971 t = 1) : ∃ n : ℤ, t = n := by
  unfold w221971 at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨n, ?_⟩
  have : (t : ℂ) = n := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]; ring
  exact_mod_cast this

private lemma w593177 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E (x + y) z = v407895 E x z + v407895 E y z := by
  simp [v407895, add_dotProduct]

private lemma w894169 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    v407895 E x (y + z) = v407895 E x y + v407895 E x z := by
  simp [v407895, mulVec_add, dotProduct_add]

private lemma w353041 (E : Matrix ι ι ℤ) (x z : ι → ℝ) : v407895 E (-x) z = -v407895 E x z := by
  simp [v407895]

private lemma w689224 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : v407895 E x y = -v407895 E y x := by
  have hA : (E.map (Int.cast : ℤ → ℝ))ᵀ = -(E.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    have h := congrFun (congrFun hE j) i
    simp only [transpose_apply, neg_apply] at h
    simp [h]
  unfold v407895
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA, neg_mulVec, dotProduct_neg]

private lemma w279557 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x : ι → ℝ) : v407895 E x x = 0 := by
  have := w689224 hE x x; linarith

private lemma w921701 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y z : ι → ℝ}
    (hy : Dual E L y) (hz : Dual E L z) : Dual E L (y + z) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  obtain ⟨n, hn⟩ := hz a ha
  exact ⟨m + n, by rw [w593177, hm, hn]; push_cast; ring⟩

private lemma w335306 {E : Matrix ι ι ℤ} {L : AddSubgroup (ι → ℤ)} {y : ι → ℝ}
    (hy : Dual E L y) : Dual E L (-y) := by
  intro a ha
  obtain ⟨m, hm⟩ := hy a ha
  exact ⟨-m, by rw [w353041, hm]; push_cast; ring⟩

private def v224228 (E : Matrix ι ι ℤ) (W : Submodule ℝ (ι → ℝ)) (w : W) :
    (W → ℂ) →ₗ[ℂ] (W → ℂ) where
  toFun F p := w221971 (v407895 E w p / 2) * F (p + w)
  map_add' F G := by funext p; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma w082536 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w w' : W) :
    (v224228 E W w).comp (v224228 E W w') = w221971 (v407895 E w' w) • (v224228 E W w').comp (v224228 E W w) := by
  ext F p
  simp only [v224228, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add]
  have key : w221971 (v407895 E w p / 2) * w221971 (v407895 E w' (p + w) / 2) =
      w221971 (v407895 E w' w) * (w221971 (v407895 E w' p / 2) * w221971 (v407895 E w (p + w') / 2)) := by
    rw [← w232222, ← w232222, ← w232222]
    congr 1
    rw [w894169, w894169, w689224 hE w w']
    ring
  rw [add_right_comm p w' w, ← mul_assoc, key]
  ring

private lemma w621189 {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {W : Submodule ℝ (ι → ℝ)} (w : W) :
    (v224228 E W w).comp (v224228 E W (-w)) = LinearMap.id := by
  ext F p
  simp only [v224228, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.id_coe, id_eq, Submodule.coe_add, Submodule.coe_neg, add_neg_cancel_right]
  rw [← mul_assoc, ← w232222, w353041, w894169, w279557 hE]
  have : v407895 E w p / 2 + -(v407895 E w p + 0) / 2 = 0 := by ring
  rw [this, w849857, one_mul]

private lemma w970696 {E : Matrix ι ι ℤ} {W : Submodule ℝ (ι → ℝ)}
    (w351038 : ∀ y z (f : (ι → ℝ) → ℂ), w062698 E y (w062698 E z f) = w221971 (v407895 E z y / 2) • w062698 E (y + z) f)
    (θ : (ι → ℝ) → ℂ) (w : W) (y : ι → ℝ) :
    v224228 E W w (fun x : W => w062698 E y θ x) = w221971 (v407895 E y w / 2) • fun x : W => w062698 E (w + y) θ x := by
  funext p
  have h := congrFun (w351038 w y θ) p
  simp only [v224228, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Pi.smul_apply]
  exact h

theorem w961925 : v191352 → w998768 := by
  intro hA1 ι _ _ E θ L W r hE ⟨y₀, hy₀, hθ⟩ w578199
  have w351038 := (hA1 ι E 0).1
  let family : {y : ι → ℝ // Dual E L y} → (W → ℂ) := fun y x => w062698 E y.1 θ x
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℂ (W → ℂ), V = Submodule.span ℂ (Set.range family) := ⟨_, rfl⟩
  obtain ⟨b, w814434, w847326, w148642⟩ := exists_linearIndependent ℂ (Set.range family)
  have hcard : #b < r := by
    by_contra h
    rw [not_lt] at h
    rw [← Cardinal.mk_fin r] at h
    obtain ⟨g⟩ := (Cardinal.le_def _ _).1 h
    choose y hy using fun i => w814434 (g i).2
    obtain ⟨ξ, hξ, hsum⟩ := w578199 (fun i => (y i).1) (fun i => (y i).2)
    apply hξ
    funext i
    refine Fintype.linearIndependent_iff.1 (w148642.comp g g.injective) ξ ?_ i
    funext x
    have := hsum x x.2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hy]
    exact this
  have hrank : Module.rank ℂ V < r := by
    rw [hV, ← w847326, rank_span_set w148642]
    exact hcard
  have : FiniteDimensional ℂ V :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans (Cardinal.natCast_lt_aleph0))
  have hpos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨family ⟨y₀, hy₀⟩, hV ▸ Submodule.subset_span ⟨_, rfl⟩⟩, fun h0 => hθ ?_⟩
    have h := congrFun (congrArg Subtype.val h0) 0
    simpa [family, w062698, v407895, w221971] using h
  refine ⟨Module.finrank ℂ V, hpos, Module.finrank_lt_of_rank_lt hrank, ?_⟩
  intro w hw w' hw' w959680 w639998
  have hmaps : ∀ u : W, Dual E L u → ∀ F ∈ V, v224228 E W u F ∈ V := by
    intro u hu F hF
    have hle : V ≤ V.comap (v224228 E W u) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, w970696 w351038]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, w921701 hu y.2⟩, rfl⟩)
    exact hle hF
  have w557112 : ∀ (u : W) (hu : Dual E L u), LinearMap.det ((v224228 E W u).restrict (hmaps u hu)) ≠ 0 := by
    intro u hu
    have w247376 : Dual E L ((-u : W) : ι → ℝ) := by
      rw [Submodule.coe_neg]; exact w335306 hu
    have h : ((v224228 E W u).restrict (hmaps u hu)).comp ((v224228 E W (-u)).restrict (hmaps (-u) w247376))
        = LinearMap.id := by
      refine LinearMap.ext fun F => Subtype.ext ?_
      simpa using LinearMap.congr_fun (w621189 hE u) F
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h'
    exact left_ne_zero_of_mul_eq_one h'
  set a : W := ⟨w, hw⟩
  set a' : W := ⟨w', hw'⟩
  have hcomm : ((v224228 E W a).restrict (hmaps a w959680)).comp ((v224228 E W a').restrict (hmaps a' w639998))
      = w221971 (v407895 E w' w) • ((v224228 E W a').restrict (hmaps a' w639998)).comp
        ((v224228 E W a).restrict (hmaps a w959680)) := by
    refine LinearMap.ext fun F => Subtype.ext ?_
    simpa using LinearMap.congr_fun (w082536 hE a a') F
  have w462571 : w221971 (v407895 E w' w) ^ Module.finrank ℂ V = 1 := by
    have h := congrArg LinearMap.det hcomm
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_comp] at h
    have w713276 := mul_ne_zero (w557112 a w959680) (w557112 a' w639998)
    refine mul_right_cancel₀ w713276 ?_
    linear_combination -h
  obtain ⟨n, hn⟩ := w293253 ((w056347 _ _).trans w462571)
  refine ⟨-n, ?_⟩
  rw [w689224 hE w w', mul_neg, hn]
  push_cast
  ring

end w230523
