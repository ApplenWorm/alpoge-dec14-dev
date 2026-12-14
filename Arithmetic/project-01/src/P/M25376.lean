import P.M78820

noncomputable section

open DirectSum HomogeneousLocalization w439130.V.w052580

namespace w439130.w772194.w098202

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)

lemma w775153 {f : v147945 Y} (h0 : v080867 Y f ≠ 0) (s : Submonoid.powers f) :
    IsUnit ((v080867 Y).toRingHom s) := by
  obtain ⟨_, n, rfl⟩ := s
  simpa using ((IsUnit.mk0 _ h0).pow n)

def v341367 {f : v147945 Y} (h0 : v080867 Y f ≠ 0) : Away (v545618 Y) f →+* K :=
  (IsLocalization.lift (M := Submonoid.powers f) (S := Localization.Away f)
    (w775153 Y h0)).comp (algebraMap (Away (v545618 Y) f) (Localization.Away f))

lemma w159061 {f : v147945 Y} {m : ℕ} (hf : f ∈ v545618 Y m) (h0 : v080867 Y f ≠ 0) (n : ℕ) (a : v147945 Y)
    (ha : a ∈ v545618 Y (n • m)) :
    v341367 Y h0 (Away.mk (v545618 Y) hf n a ha) = v080867 Y a / v080867 Y f ^ n := by
  rw [eq_div_iff (pow_ne_zero _ h0)]
  have e : (algebraMap (Away (v545618 Y) f) (Localization.Away f)) (Away.mk (v545618 Y) hf n a ha) =
      IsLocalization.mk' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f) := by
    rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  have h := (IsLocalization.lift_mk'_spec (S := Localization.Away f) (w775153 Y h0) a
    (v341367 Y h0 (Away.mk (v545618 Y) hf n a ha)) ⟨f ^ n, n, rfl⟩).mp
      (by rw [v341367, RingHom.comp_apply, e])
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow] at h
  rw [h, mul_comm]

lemma w188425 {f : v147945 Y} {m : ℕ} (hf : f ∈ v545618 Y m) (h0 : v080867 Y f ≠ 0) :
    Function.Injective (v341367 Y h0) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (v545618 Y) hf y
  rw [w159061, div_eq_zero_iff, or_iff_left (pow_ne_zero _ h0)] at hy
  have : a = 0 := w497968 Y ha hy
  subst this
  ext
  simp [Localization.mk_zero]

lemma w427890 {f g x : v147945 Y} {m m' : ℕ} (hf : f ∈ v545618 Y m) (hg : g ∈ v545618 Y m')
    (hx : x = f * g) (h0 : v080867 Y f ≠ 0) (hx0 : v080867 Y x ≠ 0) :
    (v341367 Y hx0).comp (awayMap (v545618 Y) hg hx) = v341367 Y h0 := by
  have hg0 : v080867 Y g ≠ 0 := by
    rw [hx, map_mul] at hx0
    exact right_ne_zero_of_mul hx0
  ext y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (v545618 Y) hf y
  rw [RingHom.comp_apply, awayMap_mk, w159061, w159061, hx]
  simp only [map_mul, map_pow]
  field_simp
  ring

lemma w834210 (b : Fin (Y.M + 1)) {v : K} (w573381 : v ∈ w838881 Y) : v / Y.x b ∈ Y.w667821 b := by
  induction w573381 using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  | zero => simp
  | add _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | smul c _ _ h =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ h c

lemma w603308 (b : Fin (Y.M + 1)) {n : ℕ} {v : K} (w573381 : v ∈ w838881 Y ^ n) :
    v / Y.x b ^ n ∈ Y.w667821 b := by
  induction w573381 using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add _ _ _ _ _ h1 h2 =>
    rw [add_div]
    exact add_mem h1 h2
  | mem_mul w hw i v _ h =>
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (w834210 Y b hw) h

lemma w045502 (b : Fin (Y.M + 1)) : v080867 Y (v724479 Y b) ≠ 0 := by
  rw [w891213]
  exact Y.x_ne b

abbrev w757807 (b : Fin (Y.M + 1)) : Away (v545618 Y) (v724479 Y b) →+* K :=
  v341367 Y (w045502 Y b)

lemma w892273 (b : Fin (Y.M + 1)) (y : Away (v545618 Y) (v724479 Y b)) :
    w757807 Y b y ∈ Y.w667821 b := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (v545618 Y) (w408226 Y b) y
  rw [w159061, w891213]
  obtain ⟨v, rfl⟩ := w663482 Y (show a ∈ v545618 Y n by simpa using ha)
  rw [v026184]
  exact w603308 Y b v.2

lemma w374619 (b i : Fin (Y.M + 1)) :
    w757807 Y b (Away.mk (v545618 Y) (w408226 Y b) 1 (v724479 Y i) (by simpa using w408226 Y i)) =
      Y.x i / Y.x b := by
  rw [w159061, w891213, w891213, pow_one]

lemma w146911 (b : Fin (Y.M + 1)) {z : K} (hz : z ∈ Y.w667821 b) :
    ∃ y, w757807 Y b y = z := by
  induction hz using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    exact ⟨_, w374619 Y b i⟩
  | algebraMap r =>
    have hr : algebraMap k (v147945 Y) r ∈ v545618 Y (0 • 1) := by
      rw [DirectSum.algebraMap_apply, zero_smul]
      exact w147429 Y 0 _
    refine ⟨Away.mk (v545618 Y) (w408226 Y b) 0 _ hr, ?_⟩
    rw [w159061, AlgHom.commutes, pow_zero, div_one]
  | add _ _ _ _ h1 h2 =>
    obtain ⟨w223984, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨w223984 + y2, map_add _ _ _⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨w223984, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨w223984 * y2, map_mul _ _ _⟩

def w528147 (b : Fin (Y.M + 1)) : Away (v545618 Y) (v724479 Y b) ≃+* Y.w667821 b :=
  RingEquiv.ofBijective ((w757807 Y b).codRestrict (Y.w667821 b) (w892273 Y b))
    ⟨fun _ _ h => w188425 Y (w408226 Y b) _ (congrArg Subtype.val h),
      fun z => (w146911 Y b z.2).imp fun _ h => Subtype.ext h⟩

@[simp] lemma w470263 (b : Fin (Y.M + 1)) (y : Away (v545618 Y) (v724479 Y b)) :
    (w528147 Y b y : K) = w757807 Y b y := rfl

end w439130.w772194.w098202
