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

theorem w329950 (a : I → ℝ≥0∞) : Tendsto a 𝒰 (𝓝 (w973788 𝒰 a)) := (𝒰.map a).le_nhds_lim

theorem w644400 (c : ℝ≥0∞) : w973788 𝒰 (fun _ => c) = c :=
  tendsto_nhds_unique (w329950 𝒰 _) tendsto_const_nhds

theorem w475259 (a b : I → ℝ≥0∞) : w973788 𝒰 (fun i => a i + b i) = w973788 𝒰 a + w973788 𝒰 b :=
  tendsto_nhds_unique (w329950 𝒰 _) ((w329950 𝒰 a).add (w329950 𝒰 b))

variable (M : I → w924590.{u} R)

def w684647 {ι : Type} [Fintype ι] (X Y : (v747052.v361912 fun i => (M i).tov747052).Sub ι) : ℝ≥0∞ :=
  w973788 𝒰 fun i => (M i).rel (w596042 X i) (w596042 Y i)

theorem w171677 (S T : ∀ i, (M i).tov747052.Sub ι) :
    w684647 𝒰 M (w816899 S) (w816899 T) = w973788 𝒰 fun i => (M i).rel (S i) (T i) := by
  rw [w684647, w156707, w156707]

theorem w384442 : w433160 (v747052.v361912 fun i => (M i).tov747052) (w684647 𝒰 M) where
  w644840 {_ _ X Y} h := by
    obtain ⟨S, rfl⟩ := w789351.2 X
    obtain ⟨T, rfl⟩ := w789351.2 Y
    simp only [w171677, fun i => (M i).w644840 (w201386.1 h i), w644400]
  w961613 X Y := by
    obtain ⟨S, rfl⟩ := w789351.2 X
    obtain ⟨T, rfl⟩ := w789351.2 Y
    simp only [← w591502, w171677, Pi.inf_apply, w924590.w961613]
  rel_add {_ _ X Y Z} h h' := by
    obtain ⟨S, rfl⟩ := w789351.2 X
    obtain ⟨T, rfl⟩ := w789351.2 Y
    obtain ⟨U, rfl⟩ := w789351.2 Z
    simp only [w171677, fun i => (M i).rel_add (w201386.1 h i) (w201386.1 h' i), w475259]
  rel_map t X Y := by
    obtain ⟨S, rfl⟩ := w789351.2 X
    obtain ⟨T, rfl⟩ := w789351.2 Y
    simp only [← w466645, ← w797968, ← w543126, w171677, Pi.sup_apply, w924590.rel_map]

def w322688 : w924590.{u} R := .v376620 _ (w684647 𝒰 M) (w384442 𝒰 M)
end Ultra

section Closure
variable {M : v747052.{u} R} {Q : w924590.{u} R} (φ : M.Hom Q.tov747052)

theorem w857984 : w433160 M fun {ι} _ A B => Q.rel (φ.app ι A) (φ.app ι B) where
  w644840 h := Q.w644840 (φ.mono h)
  w961613 A B := by rw [φ.w102243, Q.w961613]
  rel_add h h' := Q.rel_add (φ.mono h) (φ.mono h')
  rel_map t A B := by rw [φ.w107827, φ.w169061, φ.w884161, Q.rel_map]

def w317132 (X : Q.tov747052.Sub ι) : Prop := ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 X)

def w448519 (ι : Type) : Set (Submodule R (ι → Q.W)) := {X | ∃ h : X ∈ Q.D ι, ∀ [Fintype ι], w317132 φ ⟨X, h⟩}

variable {φ} in
omit [Fintype ι] in
theorem w698084 [i : Fintype ι] {X : Q.tov747052.Sub ι} : X.1 ∈ w448519 φ ι ↔ w317132 φ X :=
  ⟨fun h => h.2, fun h => ⟨X.2, fun {j} => by cases Subsingleton.elim i j; exact h⟩⟩

theorem w089868 (A : M.Sub ι) : w317132 φ (φ.app ι A) := ⟨fun _ => A, tendsto_const_nhds⟩

theorem w507349 : w520108 R Q.W (w448519 φ) where
  bot_mem ι _ := (w698084 (X := ⊥)).2 (by simpa using w089868 φ (⊥ : M.Sub ι))
  inf_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (w698084 (X := ⟨_, hX⟩ ⊓ ⟨_, hY⟩)).2 ⟨fun n => A n ⊓ B n, by simpa using v691101 hA hB⟩
  sup_mem := fun ⟨hX, h⟩ ⟨hY, h'⟩ => by
    obtain ⟨⟨A, hA⟩, B, hB⟩ := And.intro h h'
    exact (w698084 (X := ⟨_, hX⟩ ⊔ ⟨_, hY⟩)).2 ⟨fun n => A n ⊔ B n, by simpa using v235571 hA hB⟩
  map_mem t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (w698084 (X := Sub.map t ⟨_, hX⟩)).2
      ⟨fun n => (A n).map t, by simpa only [φ.w169061] using v118089 t hA⟩
  w570603 t _ := fun ⟨hX, h⟩ => by
    obtain ⟨A, hA⟩ := h
    exact (w698084 (X := Sub.v663963 t ⟨_, hX⟩)).2
      ⟨fun n => (A n).v663963 t, by simpa only [φ.w884161] using v349799 t hA⟩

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
  obtain ⟨A, hA⟩ := (w698084 (X := (w146917 φ).app ι X)).1 X.2
  exact ((EMetric.tendsto_nhds.1 hA ε hε).exists).elim fun n hn => ⟨A n, hn⟩

theorem w217230 {α : Type*} [UniformSpace α] {a b : ℕ → α} (hb : CauchySeq b)
    (h : Tendsto (fun n => (a n, b n)) atTop (uniformity α)) : CauchySeq a := by
  rw [cauchySeq_iff_tendsto, ← prod_atTop_atTop_eq] at hb ⊢
  exact ((h.comp tendsto_fst).uniformity_trans hb).uniformity_trans (h.comp tendsto_snd).uniformity_symm

theorem w665590 (h : ∀ ι [Fintype ι] (A : ℕ → M.Sub ι), CauchySeq (fun n => φ.app ι (A n)) →
    ∃ Y, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 Y)) : (w475899 φ).v875870 :=
  w706256 fun ι _ X hX => by
    choose A hA using fun n : ℕ => w409602 φ (X n) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    have w305471 : Tendsto (fun n => (φ.app ι (A n), (w146917 φ).app ι (X n))) atTop (uniformity _) :=
      uniformity_basis_edist.tendsto_right_iff.2 fun ε hε =>
        (ENNReal.tendsto_inv_nat_nhds_zero.eventually_lt_const hε).mono fun n hn => (hA n).trans hn
    have hX' : CauchySeq fun n => (w146917 φ).app ι (X n) := v293805.2 (v293805.1 hX :)
    obtain ⟨Y, hY⟩ := h ι A (w217230 hX' w305471)
    exact ⟨⟨Y.1, w698084.2 ⟨A, hY⟩⟩, w373976.2 (w373976.1 (hY.congr_uniformity w305471) :)⟩
end Closure

def v930599 (𝒰 : Ultrafilter ℕ) (M : w924590.{u} R) : M.tov747052.Hom (w322688 𝒰 fun _ => M).tov747052 :=
  Hom.w870400 fun _ => Hom.v011996 M.tov747052

theorem w902317 (𝒰 : Ultrafilter ℕ) (M : w924590.{u} R) (A B : M.tov747052.Sub ι) :
    (w322688 𝒰 fun _ => M).rel ((v930599 𝒰 M).app ι A) ((v930599 𝒰 M).app ι B) = M.rel A B :=
  (w171677 𝒰 (fun _ => M) _ _).trans (w644400 𝒰 _)

theorem w341079 {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {M : w924590.{u} R}
    {A : ℕ → M.tov747052.Sub ι} (hA : CauchySeq A) :
    Tendsto (β := (w322688 𝒰 fun _ => M).tov747052.Sub ι) (fun n => (v930599 𝒰 M).app ι (A n)) atTop
      (𝓝 (w816899 A)) := by
  refine w373976.2 (ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := EMetric.cauchySeq_iff.1 hA ε hε
  refine (eventually_ge_atTop k).mono fun n hn => ?_
  refine ((congrArg₂ (· + ·) (w171677 𝒰 (fun _ => M) _ _) (w171677 𝒰 (fun _ => M) _ _)).trans
    (w475259 𝒰 _ _).symm).trans_le (le_of_tendsto (w329950 𝒰 _) ?_)
  exact ((eventually_ge_atTop k).mono fun m hm => (hk n hn m hm).le).filter_mono h𝒰

theorem w149056 (M : w924590.{u} R) : ∃ (N : w961244.{u} R) (φ : M.tov747052.Hom N.tov747052),
    (∀ ι [Fintype ι] (B : N.tov747052.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) ∧
      ∀ ι [Fintype ι] (A B : M.tov747052.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  let δ := v930599 (hyperfilter ℕ) M
  obtain ⟨N, φ, hs, hr⟩ := w188710 (w475899 δ) <| w665590 δ fun ι _ A hA =>
    ⟨_, w341079 Nat.hyperfilter_le_atTop (by simpa only [v293805, δ, w902317] using hA)⟩
  refine ⟨N, φ.comp (w241148 δ), fun ι _ B ε hε => ?_, fun ι _ A B => (hr ι _ _).trans (w902317 _ M A B)⟩
  obtain ⟨X, rfl⟩ := hs ι B
  obtain ⟨A, hA⟩ := w409602 δ X hε
  exact ⟨A, (congrArg₂ (· + ·) (hr ι _ _) (hr ι _ _)).trans_lt hA⟩

end w357961.w289466
