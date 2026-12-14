module

public import P.M54279

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w289466
universe u
open v747052

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section Ultra
variable {I : Type} (𝒰 : Ultrafilter I)

def w973788 (a : I → ℝ≥0∞) : ℝ≥0∞ := (𝒰.map a).lim

theorem w329950 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (w973788 𝒰 a)) :=
  Ultrafilter.le_nhds_lim (𝒰.map a)

theorem w644400 (c : ℝ≥0∞) : w973788 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (w329950 𝒰 _) tendsto_const_nhds

theorem w475259 (a b : I → ℝ≥0∞) : w973788 𝒰 (fun i => a i + b i) = w973788 𝒰 a + w973788 𝒰 b :=
  tendsto_nhds_unique (w329950 𝒰 _) ((w329950 𝒰 a).add (w329950 𝒰 b))

variable (M : I → w924590.{u} R)

def w684647 {ι : Type} [Fintype ι] (X Y : (v747052.v361912 fun i => (M i).tov747052).Sub ι) : ℝ≥0∞ :=
  w973788 𝒰 fun i => (M i).rel (w596042 X i) (w596042 Y i)

section Comp
variable {N : I → v747052.{u} R}

private theorem v378741 {A : (v747052.v361912 N).Sub ι} {S : ∀ i, (N i).Sub ι} (h : w816899 S = A) :
    w596042 A = S := by
  subst h; exact w156707 S

private theorem w702655 {A B : (v747052.v361912 N).Sub ι} (h : A ≤ B) : w596042 A ≤ w596042 B :=
  w201386.1 (by rwa [w444222, w444222])

private theorem w164099 (A B : (v747052.v361912 N).Sub ι) : w596042 (A ⊓ B) = w596042 A ⊓ w596042 B :=
  v378741 (by rw [w591502, w444222, w444222])

private theorem w053540 (t : Matrix κ ι R) (A : (v747052.v361912 N).Sub ι) (B : (v747052.v361912 N).Sub κ) :
    w596042 (A.map t ⊔ B) = fun i => (w596042 A i).map t ⊔ w596042 B i := by
  refine v378741 ?_
  change w816899 ((fun i => (w596042 A i).map t) ⊔ w596042 B) = _
  rw [w543126, w466645, w444222, w444222]

private theorem w136003 (t : Matrix κ ι R) (B : (v747052.v361912 N).Sub κ) :
    w596042 (B.v663963 t) = fun i => (w596042 B i).v663963 t :=
  v378741 (by rw [w797968, w444222])
end Comp

theorem w171677 (S T : ∀ i, (M i).tov747052.Sub ι) :
    w684647 𝒰 M (w816899 S) (w816899 T) = w973788 𝒰 fun i => (M i).rel (S i) (T i) := by
  simp only [w684647, w156707]

theorem w384442 : w433160 (v747052.v361912 fun i => (M i).tov747052) (w684647 𝒰 M) :=
  ⟨fun h => by simp only [w684647, fun i => (M i).w644840 (w702655 h i), w644400],
    fun _ _ => by simp only [w684647, w164099, Pi.inf_apply, w924590.w961613],
    fun h h' => by
      simp only [w684647, ← w475259, fun i => (M i).rel_add (w702655 h i) (w702655 h' i)],
    fun _ _ _ => by simp only [w684647, w053540, w136003, w924590.rel_map]⟩

def w322688 : w924590.{u} R := .v376620 _ (w684647 𝒰 M) (w384442 𝒰 M)
end Ultra

section Closure
variable {M : v747052.{u} R} {Q : w924590.{u} R} (φ : M.Hom Q.tov747052)

theorem w857984 : w433160 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) :=
  ⟨fun h => Q.w644840 (φ.mono h), fun _ _ => by simp only [Hom.w102243, w924590.w961613],
    fun h h' => Q.rel_add (φ.mono h) (φ.mono h'),
    fun _ _ _ => by simp only [Hom.w107827, Hom.w169061, Hom.w884161, w924590.rel_map]⟩

def w317132 (X : Q.tov747052.Sub ι) : Prop :=
  ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def w448519 (ι : Type) : Set (Submodule R (ι → Q.W)) :=
  {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], w317132 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem w698084 [i : Fintype ι] {X : Q.tov747052.Sub ι} : X.1 ∈ w448519 φ ι ↔ w317132 φ X := by
  exact ⟨fun h => h.2, fun hX => ⟨X.2, fun {j} => Subsingleton.elim i j ▸ hX⟩⟩

theorem w089868 (A : M.Sub ι) : w317132 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem w507349 : w520108 R Q.W (w448519 φ) := by
  constructor
  · intro ι _
    exact (w698084 (X := ⊥)).2 (φ.w696044 (ι := ι) ▸ w089868 φ ⊥)
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (w698084 (X := ⟨A, hA.1⟩ ⊓ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊓ b n, (v691101 ha hb).congr fun n => (φ.w102243 _ _).symm⟩
  · intro ι _ A B hA hB
    obtain ⟨a, ha⟩ := hA.2
    obtain ⟨b, hb⟩ := hB.2
    exact (w698084 (X := ⟨A, hA.1⟩ ⊔ ⟨B, hB.1⟩)).2
      ⟨fun n => a n ⊔ b n, (v235571 ha hb).congr fun n => (φ.w107827 _ _).symm⟩
  · intro ι κ _ _ t A hA
    obtain ⟨a, ha⟩ := hA.2
    exact (w698084 (X := Sub.map t ⟨A, hA.1⟩)).2
      ⟨fun n => (a n).map t, (v118089 t ha).congr fun n => (φ.w169061 t _).symm⟩
  · intro ι κ _ _ t B hB
    obtain ⟨b, hb⟩ := hB.2
    exact (w698084 (X := Sub.v663963 t ⟨B, hB.1⟩)).2
      ⟨fun n => (b n).v663963 t, (v349799 t hb).congr fun n => (φ.w884161 t _).symm⟩

def w350591 : v747052.{u} R := .v376620 Q.W (w448519 φ) (w507349 φ)

def w146917 : (w350591 φ).Hom Q.tov747052 where
  app _ _ :=
    { toFun X := ⟨X.1, X.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  w169061 _ _ := rfl
  w884161 _ _ := rfl

def w241148 : M.Hom (w350591 φ) where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, w698084.2 (w089868 φ A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.w107827 A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.w102243 A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.w922136 (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.w696044 (ι := ι)) :) }
  w169061 t A := Subtype.ext (congrArg Subtype.val (φ.w169061 t A) :)
  w884161 t A := Subtype.ext (congrArg Subtype.val (φ.w884161 t A) :)

def w475899 : w924590.{u} R := .v376620 (w350591 φ) _ (w857984 (w146917 φ))

theorem w409602 (X : (w475899 φ).tov747052.Sub ι) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ A, edist (φ.app ι A) ((w146917 φ).app ι X) < ε := by
  obtain ⟨A, hA⟩ := (w698084 (φ := φ) (X := (w146917 φ).app ι X)).1 X.2
  obtain ⟨n, hn⟩ := (hA.eventually (Metric.eball_mem_nhds _ hε)).exists
  exact ⟨A n, Metric.mem_eball.1 hn⟩

theorem w217230 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans
    (h.comp tendsto_snd).uniformity_symm

theorem w665590 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (w475899 φ).v875870 := by
  refine w706256 fun ι _ X hX => ?_
  choose A hA using fun n : ℕ => w409602 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  have w752278 : Tendsto (fun n => (φ.app ι (A n), (w146917 φ).app ι (X n))) atTop
      (uniformity _) := by
    refine uniformity_basis_edist.tendsto_right_iff.2 fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_inv_nat_nhds_zero.eventually (eventually_lt_nhds hε)]
      with n hn using (hA n).trans hn
  have w327966 : CauchySeq fun n => (w146917 φ).app ι (X n) :=
    (v293805 (M := Q)).2 ((v293805 (M := w475899 φ)).1 hX)
  obtain ⟨Y, hY⟩ := h ι A (w217230 w327966 w752278)
  exact ⟨⟨Y.1, (w698084 (X := Y)).2 ⟨A, hY⟩⟩,
    (w373976 (M := w475899 φ)).2 ((w373976 (M := Q)).1 (hY.congr_uniformity w752278))⟩
end Closure

def v930599 (𝒰 : Ultrafilter ℕ) (M : w924590.{u} R) : M.tov747052.Hom (w322688 𝒰 fun _ => M).tov747052 :=
  Hom.w870400 fun _ => Hom.v011996 M.tov747052

private theorem w935844 (𝒰 : Ultrafilter ℕ) (M : w924590.{u} R) (A : M.tov747052.Sub ι) :
    (v930599 𝒰 M).app ι A = w816899 fun _ => A :=
  Hom.w794388 _ A

theorem w902317 (𝒰 : Ultrafilter ℕ) (M : w924590.{u} R) (A B : M.tov747052.Sub ι) :
    (w322688 𝒰 fun _ => M).rel ((v930599 𝒰 M).app ι A) ((v930599 𝒰 M).app ι B) = M.rel A B := by
  change w684647 𝒰 (fun _ => M) _ _ = _
  rw [w935844, w935844, w171677, w644400]

theorem w341079 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : w924590.{u} R}
    {A : ℕ → M.tov747052.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (w322688 𝒰 fun _ => M).tov747052.Sub ι) (fun n => (v930599 𝒰 M).app ι (A n)) atTop
      (𝓝 (w816899 A)) := by
  refine (w373976 (M := w322688 𝒰 fun _ => M)).2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := v293805.1 hA (ε / 2) (ENNReal.half_pos hε.ne')
  have w000881 : ∀ᶠ i in (𝒰 : Filter ℕ), k ≤ i := h𝒰 (eventually_ge_atTop k)
  filter_upwards [eventually_ge_atTop k] with n hn
  change w684647 𝒰 (fun _ => M) _ _ + w684647 𝒰 (fun _ => M) _ _ ≤ ε
  rw [w935844, w171677, w171677, ← ENNReal.add_halves ε]
  exact add_le_add (le_of_tendsto (w329950 𝒰 _) (w000881.mono fun i hi => hk n hn i hi))
    (le_of_tendsto (w329950 𝒰 _) (w000881.mono fun i hi => hk i hi n hn))

theorem w149056 (M : w924590.{u} R) : ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    (∀ ι [Fintype ι] (B : N.tov747052.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le _⟩
  have hc : (w475899 (v930599 𝒰 M)).v875870 := by
    refine w665590 _ fun ι _ A hA => ⟨_, w341079 h𝒰 ?_⟩
    rw [v293805] at hA ⊢
    simpa only [w902317] using hA
  obtain ⟨N, ψ, hs, hr⟩ := w188710 _ hc
  refine ⟨N, ψ.comp (w241148 (v930599 𝒰 M)), fun ι _ B ε hε => ?_, fun ι _ A B => ?_⟩
  · obtain ⟨X, rfl⟩ := hs ι B
    obtain ⟨A, hA⟩ := w409602 (v930599 𝒰 M) X hε
    refine ⟨A, ?_⟩
    rw [w162252] at hA ⊢
    exact (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA
  · exact (hr ι _ _).trans (w902317 𝒰 M A B)

end w357961.w289466
