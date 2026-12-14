module

public import P.M65676

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.w766543
open v556251
variable {T : v556251} {ι : Type} [Fintype ι] {S U X Y : T.Sub ι} {A B : ℕ → T.Sub ι}

theorem w668788 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (hX : ∀ n, X ≤ A n)
    (hY : ∀ n, B n ≤ Y) : X ≤ Y :=
  T.strict <| le_zero_iff.1 <| ge_of_tendsto' h fun n =>
    (T.tow924590.w473026 (hX n) Y).trans (T.tow924590.w895721 _ (hY n))

theorem w986265 (h : Tendsto (fun n => T.rel (A n) (B n)) atTop (𝓝 0)) (X : T.Sub ι) :
    Tendsto (fun n => T.rel (A n ⊔ X) (B n ⊔ X)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun _ => T.tow924590.w650781 _ _ _

theorem w059292 (hA : ∀ n, A n ∈ T.L ι) (anti : Antitone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A 0) (A n) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, B ≤ A n) ∧ Tendsto (fun n => T.rel (A n) B) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.down A anti (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, add_zero] using hB), fun n => T.strict (h₀ n), hB⟩

theorem w425924 (hA : ∀ n, A n ∈ T.L ι) (mono : Monotone A) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (bdd : ∀ n, T.rel (A n) (A 0) ≤ c) :
    ∃ B ∈ T.L ι, (∀ n, A n ≤ B) ∧ Tendsto (fun n => T.rel B (A n)) atTop (𝓝 0) := by
  obtain ⟨B, h₀, hB⟩ := T.complete.up A mono (ne_top_of_le_ne_top hc (iSup_le bdd))
  exact ⟨B, T.closed A B hA (by simpa only [h₀, zero_add] using hB), fun n => T.strict (h₀ n), hB⟩

theorem w479343 (φ : ℝ) (hS : S ∈ T.C ι) : T.rel (T.w247121 φ S) (T.w857491 φ (T.o.pow ι)) ≠ ∞ :=
  w738040.w306537 (N := T.tow738040) ⟨_, w365692 φ hS⟩ ⟨_, w043934 φ⟩

theorem w934844 (n : ℕ) (S : T.Sub ι) : T.w247121 (n + 1 : ℕ) S ⊔ T.w857491 n (T.o.pow ι) = T.w247121 n S :=
  w308557 (Nat.cast_le.2 n.le_succ) S

theorem w623468 (hA : ∀ k, A k ∈ T.C ι) (anti : Antitone A) : ∃ S ∈ T.C ι, ∀ n : ℕ,
    (∀ k, T.w247121 n S ≤ T.w247121 n (A k)) ∧ Tendsto (fun k => T.rel (T.w247121 n (A k)) (T.w247121 n S)) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => w059292 (A := fun k => T.w247121 n (A k))
    (fun k => w365692 n (hA k)) (fun k k' h => w064558 n (anti h)) (w479343 n (hA 0))
    fun k => T.tow924590.w895721 _ (w548318 n _)
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (w668788 (w986265 (lim (n + 1)) _) (fun k => (le n k).trans (w934844 n _).ge) fun _ => le_rfl)
    (w668788 (lim n) (fun k => (sup_le_sup_right (le (n + 1) k) _).trans (w934844 n _).le)
      fun _ => le_rfl)
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.w247121 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem w918040 (hA : ∀ k, A k ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι) (hAU : ∀ k, A k ≤ U) :
    ∃ S ∈ T.C ι, ∀ n : ℕ,
      (∀ k, T.w247121 n (A k) ≤ T.w247121 n S) ∧ Tendsto (fun k => T.rel (T.w247121 n S) (T.w247121 n (A k))) atTop (𝓝 0) := by
  choose B mem le lim using fun n : ℕ => w425924 (A := fun k => T.w247121 n (A k))
    (fun k => w365692 n (hA k)) (fun k k' h => w064558 n (mono h)) (w479343 n hU)
    fun k => (T.tow924590.w473026 (w064558 n (hAU k)) _).trans
      (T.tow924590.w895721 _ (w548318 n _))
  obtain ⟨S, hS, e⟩ := T.limit B mem fun n => le_antisymm
    (w668788 (lim n) (fun _ => le_rfl)
      fun k => (w934844 n _).ge.trans (sup_le_sup_right (le (n + 1) k) _))
    (w668788 (w986265 (lim (n + 1)) _) (fun _ => le_rfl) fun k => (w934844 n _).le.trans (le n k))
  refine ⟨S, hS, fun n => ?_⟩
  rw [show T.w247121 n S = B n from e n]
  exact ⟨le n, lim n⟩

theorem w971194 {s : Set (T.Sub ι)} (h : T.w622294 s S) : T.w891779 s = S := by
  have ex : ∃ S, T.w622294 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [w891779, dite_eq_left ex]
  exact le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

theorem w171873 {s : Set (T.Sub ι)} (h : T.w171192 s S) : T.v164534 s = S := by
  have ex : ∃ S, T.w171192 s S := ⟨S, h⟩
  have h' := ex.choose_spec
  rw [v164534, dite_eq_left ex]
  exact le_antisymm (h'.2.2 _ h.1 h.2.1) (h.2.2 _ h'.1 h'.2.1)

theorem w460699 {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    ∃ S, T.w622294 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel (A t) (T.w247121 φ S)) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := w623468 (A := fun k => A k) (fun k => hA k)
    fun k k' hk => anti (Nat.cast_le.2 hk)
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => w733473 hS (hA t) fun n => ?_,
    fun B hB le => w733473 hB hS fun n => ?_⟩, fun φ => ?_⟩
  · exact (w460724 n S).trans (((h n).1 ⌈t⌉₊).trans (w064558 n (anti (Nat.le_ceil t))))
  · exact w668788 (h n).2 (fun k => (le _ ⟨k, rfl⟩).trans (w460724 n _)) fun _ => le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (T.tow924590.w473026 ((anti (Nat.floor_le ht)).trans (w460724 _ _)) _).trans
      (T.tow924590.w895721 _ (w523943 (Nat.le_ceil φ) S))

theorem w300403 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (hAU : ∀ t, A t ≤ U) :
    ∃ S, T.w171192 (Set.range A) S ∧ ∀ φ, Tendsto (fun t => T.rel S (T.w247121 φ (A t))) atTop (𝓝 0) := by
  obtain ⟨S, hS, h⟩ := w918040 (A := fun k => A k) (fun k => hA k)
    (fun k k' hk => mono (Nat.cast_le.2 hk)) hU fun k => hAU k
  refine ⟨S, ⟨hS, Set.forall_mem_range.2 fun t => w733473 (hA t) hS fun n => ?_,
    fun B hB le => w733473 hS hB fun n => ?_⟩, fun φ => ?_⟩
  · exact ((mono (Nat.le_ceil t)).trans (w460724 n _)).trans ((h n).1 ⌈t⌉₊)
  · exact w668788 (h n).2 (fun _ => w460724 n S) fun k => w064558 n (le _ ⟨k, rfl⟩)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((h ⌈φ⌉₊).2.comp tendsto_nat_floor_atTop) (fun _ => zero_le) fun t => ?_
    exact (T.tow924590.w473026 (w460724 _ S) _).trans (T.tow924590.w895721 _
      ((w523943 (Nat.le_ceil φ) _).trans (w064558 φ (mono (Nat.floor_le zero_le)))))

theorem w731342 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ :=
  ne_top_of_le_ne_top (T.fin _ (w365692 0 hS)).1 (T.tow924590.w473026 (w460724 0 S) _)

theorem w063108 (hS : S ∈ T.C ι) (h : T.rel (T.o.pow ι) S ≠ ∞) : S ∈ T.L ι := by
  obtain ⟨B, hB, le, lim⟩ := w059292 (A := fun n => T.w247121 n S) (fun n => w365692 n hS)
    (fun n n' hn => w523943 (Nat.cast_le.2 hn) S) (ENNReal.add_ne_top.2 ⟨(T.fin _ (w365692 (0 : ℕ) hS)).1, h⟩)
    fun n => (T.w668624 _ (T.o.pow ι) _).trans
      (add_le_add_right (T.tow924590.w895721 _ (w460724 n S)) _)
  rwa [le_antisymm (w668788 lim (fun n => w460724 n S) fun _ => le_rfl) (w733473 (T.w455080 ι hB) hS le)]

end w357961.w766543
