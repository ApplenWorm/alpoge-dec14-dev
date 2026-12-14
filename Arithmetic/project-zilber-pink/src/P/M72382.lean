module
public import P.M65676

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w766543
open v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem w668788 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0))
    (hX : ∀ n, X ≤ A n) (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| nonpos_iff_eq_zero.1 <| ge_of_tendsto' h fun n =>
    (T.w473026 (hX n) Y).trans (T.w895721 _ (hY n))

theorem w986265 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.w650781 _ _ X

theorem w059292 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, add_zero] using hB), fun n => T.strict (h0 n), hB⟩

theorem w425924 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h0, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h0, zero_add] using hB), fun n => T.strict (h0 n), hB⟩

theorem w479343 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.w247121 φ S) (T.w857491 φ (T.o.pow ι)) ≠ ∞ :=
  T.w306537 ⟨_, w365692 φ hS⟩ ⟨_, w043934 φ⟩

theorem w934844 (n : ℕ) (S : T.Sub ι) : T.w247121 (n + 1 : ℕ) S ⊔ T.w857491 n (T.o.pow ι) = T.w247121 n S :=
  w308557 (by exact_mod_cast n.le_succ) S

theorem w623468 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.w247121 n S ≤ T.w247121 n (A k)) ∧
      Tendsto (fun k => T.rel (T.w247121 n (A k)) (T.w247121 n S)) atTop (𝓝 0) := by
  have lim (n : ℕ) := w059292 (A := fun k => T.w247121 n (A k)) (fun k => w365692 _ (hA k))
    (fun k l h => w064558 _ (anti h)) (w479343 n (hA 0)) fun k =>
      T.w895721 _ (w548318 _ _)
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.w857491 n (T.o.pow ι) := by
    have hs := by simpa only [w934844] using w986265 (hlim (n + 1)) (T.w857491 n (T.o.pow ι))
    have le k : L (n + 1) ⊔ T.w857491 n (T.o.pow ι) ≤ T.w247121 n (A k) :=
      w934844 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (w668788 (B := fun _ => _) hs (hle n) fun _ => le_rfl)
      (w668788 (B := fun _ => _) (hlim n) le fun _ => le_rfl)
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.w247121 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem w918040 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.w247121 n (A k) ≤ T.w247121 n S) ∧
        Tendsto (fun k => T.rel (T.w247121 n S) (T.w247121 n (A k))) atTop (𝓝 0) := by
  have lim (n : ℕ) := w425924 (A := fun k => T.w247121 n (A k)) (fun k => w365692 _ (hA k))
    (fun k l h => w064558 _ (mono h)) (w479343 n hU) fun k =>
      (T.w473026 (w064558 _ (hAU k)) _).trans (T.w895721 _ (w548318 _ _))
  choose L hL hle hlim using lim
  have step (n : ℕ) : L n = L (n + 1) ⊔ T.w857491 n (T.o.pow ι) := by
    have hs := by simpa only [w934844] using w986265 (hlim (n + 1)) (T.w857491 n (T.o.pow ι))
    have le k : T.w247121 n (A k) ≤ L (n + 1) ⊔ T.w857491 n (T.o.pow ι) :=
      w934844 n (A k) ▸ sup_le_sup_right (hle _ k) _
    exact le_antisymm (w668788 (A := fun _ => _) (hlim n) (fun _ => le_rfl) le)
      (w668788 (A := fun _ => _) hs (fun _ => le_rfl) (hle n))
  exact (T.limit L hL step).imp fun S ⟨hS, hw⟩ =>
    ⟨hS, fun n => (show T.w247121 n S = L n from hw n) ▸ ⟨hle n, hlim n⟩⟩

theorem w971194 {s : Set (T.Sub ι)} (h : T.w622294 s S) : T.w891779 s = S := by
  have e : ∃ S, T.w622294 s S := ⟨S, h⟩
  simp only [v556251.w891779, e, ↓reduceDIte]
  exact le_antisymm (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1) (e.choose_spec.2.2 _ h.1 h.2.1)

theorem w171873 {s : Set (T.Sub ι)} (h : T.w171192 s S) : T.v164534 s = S := by
  have e : ∃ S, T.w171192 s S := ⟨S, h⟩
  simp only [v556251.v164534, e, ↓reduceDIte]
  exact le_antisymm (e.choose_spec.2.2 _ h.1 h.2.1) (h.2.2 _ e.choose_spec.1 e.choose_spec.2.1)

theorem w460699 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.w622294 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.w247121 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := w623468 (A := fun k : ℕ => A k) (fun k => hA k)
    fun k l h => anti (Nat.cast_le.2 h)
  refine ⟨S, ⟨hS, ?_, fun B hB hBA => w733473 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact w733473 hS (hA t) fun n =>
      ((w460724 _ S).trans ((hle n).1 ⌈t⌉₊)).trans (w064558 _ (anti (Nat.le_ceil t)))
  · exact w668788 (B := fun _ => _) (hle n).2
      (fun k => (hBA _ ⟨k, rfl⟩).trans (w460724 _ _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (T.w473026 ((anti (Nat.floor_le ht)).trans (w460724 _ _)) _).trans
      (T.w895721 _ (w523943 (Nat.le_ceil φ) S))

theorem w300403 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A)
    (hU : U ∈ T.C ι) (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.w171192 (Set.range A) S ∧
      ∀ φ, Tendsto (fun t => T.rel S (T.w247121 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, hle⟩ := w918040 (A := fun k : ℕ => A k) (fun k => hA k)
    (fun k l h => mono (Nat.cast_le.2 h)) hU fun k => hAU k
  refine ⟨S, ⟨hS, ?_, fun B hB hAB => w733473 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact w733473 (hA t) hS fun n =>
      ((mono (Nat.le_ceil t)).trans (w460724 _ _)).trans ((hle n).1 ⌈t⌉₊)
  · exact w668788 (A := fun _ => _) (hle n).2 (fun _ => w460724 _ _)
      fun k => w064558 _ (hAB _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hle ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.w895721 _
      ((w064558 _ (mono (Nat.floor_le t.2))).trans (w523943 (Nat.le_ceil φ) _))).trans
      (T.w473026 (w460724 _ S) _)

theorem w731342 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (w365692 0 hS)).1 (T.w473026 (w460724 0 S) _)

theorem w063108 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, hBS, hlim⟩ := w059292 (A := fun n : ℕ => T.w247121 n S) (fun n => w365692 _ hS)
    (fun m n h => w523943 (Nat.cast_le.2 h) S) h fun n =>
      (T.w895721 _ (w460724 _ S)).trans <| (T.w190774 _ S).le.trans <|
        T.w473026 (T.w181628 _ (Nat.cast_nonneg 0) _ (T.w455080 ι (T.w217317 ι))) S
  exact le_antisymm (w733473 (T.w455080 ι hB) hS hBS)
    (w668788 (B := fun _ => B) hlim (fun _ => w460724 _ S) fun _ => le_rfl) ▸ hB

end w357961.w766543
