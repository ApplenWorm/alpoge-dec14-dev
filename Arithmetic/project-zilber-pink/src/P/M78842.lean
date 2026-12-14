module

public import P.M55302
public import P.M26432

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]
namespace w478601
variable (F : w478601 M I) {f g h : I → ℤ} {Y Z : M.Sub Unit} {A B : Set I}
def v804236 (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) : M.Sub Unit :=
  ((Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n}
def w779923 (f : I → ℤ) (Z : M.Sub Unit) : M.Sub Unit := ⨆ n, F.v804236 f Z n
def w441683 (h : I → ℤ) (Z : M.Sub Unit) : Prop := ∀ m, ∀ w ∈ v602622 Z, F.p {k | h k = m} w ∈ v602622 Z
variable {F}
theorem v208099.v791119 {c : w904492.v174840 M} (hc : F.v208099 c f) (n : ℤ) : c.z.step n = F.E {k | n ≤ f k} := by
  rw [(hc n).1]; congr 1; ext; simp
theorem v208099.w979995 {c : w904492.v174840 M} (hc : F.v208099 c f) (n : ℤ) :
    c.z'.step (-n) = F.E {k | f k ≤ n} := by
  rw [(hc _).2]; congr 1; ext; simp
theorem v208099.w888118 {c : w904492.v174840 M} (hc : F.v208099 c f) (Z : M.Sub Unit) :
    c.w888118 Unit Z = F.w779923 f Z := by
  refine iSup_congr fun m => ?_
  have e : c.z.step ((m : ℝ) + 1) = F.E {k | m < f k} := by
    rw [(hc _).1]; congr 1; ext k; change (m : ℝ) + 1 ≤ f k ↔ m + 1 ≤ f k; norm_cast
  simp only [w778425, v804236, e, hc.v791119, hc.w979995]
theorem v208099.eq {c c' : w904492.v174840 M} (hc : F.v208099 c f) (hc' : F.v208099 c' f) :
    c'.z = c.z ∧ c'.z' = c.z' :=
  ⟨w560912.ext (funext fun a => (hc' a).1.trans (hc a).1.symm),
    w560912.ext (funext fun a => (hc' a).2.trans (hc a).2.symm)⟩
variable (F)
theorem w826480 (f : I → ℤ) : Monotone (F.w779923 f) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)
theorem w946286 (f : I → ℤ) (Z : M.Sub Unit) : val (F.w779923 f Z) = val Z := by
  obtain ⟨c, hc⟩ := F.w823411 f
  rw [← hc.w888118]; exact c.w947992 Unit Z
theorem w335195 (f : I → ℤ) (Y Z : M.Sub Unit) : w919496.v560712 (F.w779923 f Y) (F.w779923 f Z) ≤ w919496.v560712 Y Z :=
  w919496.w446086 (F.w826480 f) (F.w946286 f) Y Z
theorem w822391 {c c' : w904492.v174840 M} (hc : F.v208099 c f) (hc' : F.v208099 c' g)
    (hB : ∀ k ∉ B, f k = g k) (X : w657597 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    w919496.v560712 (X.w467236 γ c) (X.w467236 γ c') ≤ 4 * val (F.E B) := by
  have off : ∀ P : ℤ → Prop, F.E {k | P (f k)} ⊓ F.E Bᶜ = F.E {k | P (g k)} ⊓ F.E Bᶜ := fun P => by
    rw [← w741550, ← w741550]; congr 1; ext k
    exact and_congr_left fun hk => by change P (f k) ↔ P (g k); rw [hB k hk]
  have := w657597.w822391 hγ X c c' (F.w483480 Bᶜ)
    (fun a => by simp only [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2, w353939, and_self])
    fun a => by
      rw [(hc a).1, (hc a).2, (hc' a).1, (hc' a).2]
      exact ⟨off fun n : ℤ => a ≤ (n : ℝ), off fun n : ℤ => a ≤ -(n : ℝ)⟩
  rwa [compl_compl] at this
theorem w808376 (hB : ∀ k ∉ B, f k = g k) (Z : M.Sub Unit) :
    w919496.v560712 (F.w779923 f Z) (F.w779923 g Z) ≤ 4 * val (F.E B) := by
  obtain ⟨c, hc⟩ := F.w823411 f; obtain ⟨c', hc'⟩ := F.w823411 g
  have h1 : (1 : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simp
  have := F.w822391 hc hc' hB (w657597.const Z) h1
  rwa [w657597.w450087 h1, w657597.w450087 h1, hc.w888118, hc'.w888118] at this
variable {F}
theorem w323018 {n : ℤ} {y : M.W} :
    y ∈ v602622 (F.v804236 f Z n) ↔ ∃ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) ∧ F.p {k | f k = n} z = y := by
  constructor
  · intro hy
    obtain ⟨u, hu, v, w573381, rfl⟩ := w039789.1 (w362631.1 hy).1
    refine ⟨u, (w362631.1 hu).1, (w362631.1 hu).2, ?_⟩
    rw [← add_zero (F.p {k | f k = n} u), ← w400189 w573381 (B := {k | f k = n}) (by tiles), ← map_add,
      w686579 (w362631.1 hy).2 (B' := {k | n ≤ f k}) (by tiles), map_add,
      F.w191126.1 (w362631.1 hu).2,
      F.w191126.1 (w319274 (w689939 (B := {k | n ≤ f k}) fun k (hk : n < f k) => hk.le) w573381)]
  · rintro ⟨z, hz, hz', rfl⟩
    refine w362631.2 ⟨w039789.2 ⟨z, w362631.2 ⟨hz, hz'⟩,
      -F.p ({k | n ≤ f k} ∩ {k | f k = n}ᶜ) z,
      neg_mem (w202270 hz' (C := {k | n < f k}) (by tiles)), ?_⟩,
      w202270 hz' (C := {k | f k ≤ n}) (by tiles)⟩
    nth_rewrite 1 [← F.w191126.1 hz']
    rw [← F.w437354 _ {k | f k = n}, add_neg_cancel_right,
      w686579 hz' (B' := {k | f k = n}) (by tiles)]
theorem w357954 {n : ℤ} {z : M.W} (hz : z ∈ v602622 Z) (hz' : z ∈ v602622 (F.E {k | n ≤ f k})) :
    F.p {k | f k = n} z ∈ v602622 (F.w779923 f Z) :=
  w319274 (le_iSup (F.v804236 f Z) n) (w323018.2 ⟨z, hz, hz', rfl⟩)
theorem w366166 {s : Finset ℤ} (hs : ∀ k, f k ∈ s) : F.w779923 f Z = s.sup (F.v804236 f Z) := by
  refine le_antisymm (iSup_le fun n => ?_) (Finset.sup_le fun n _ => le_iSup (F.v804236 f Z) n)
  by_cases h : n ∈ s
  · exact Finset.le_sup h
  refine w876561 fun y hy => ?_
  obtain ⟨z, -, -, rfl⟩ := w323018.1 hy
  rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n})
    fun k (hk : f k = n) => h (hk ▸ hs k), w905149]; exact zero_mem _
theorem w074739 {T : Submodule K M.W}
    (H : ∀ n, ∀ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ T) :
    v602622 (F.w779923 f Z) ≤ T := by
  rw [w366166 (s := Finset.univ.image f) (by simp)]
  exact w089527 fun n _ y hy => by
    obtain ⟨z, hz, hz', rfl⟩ := w323018.1 hy; exact H n z hz hz'
theorem w053260 {T : M.Sub Unit}
    (H : ∀ n, ∀ z ∈ v602622 Z, z ∈ v602622 (F.E {k | n ≤ f k}) → F.p {k | f k = n} z ∈ v602622 T) : F.w779923 f Z ≤ T :=
  w876561 fun _ hw => w074739 H hw
theorem w687101 {T : M.Sub Unit} (w512847 : F.w441683 h Z) (H : ∀ k₀, ∀ z ∈ v602622 Z,
    z ∈ v602622 (F.E {k | f k₀ ≤ f k ∧ h k = h k₀}) → F.p {k | f k = f k₀} z ∈ v602622 T) : F.w779923 f Z ≤ T := by
  refine w053260 fun n z hz hz' => ?_
  rw [← F.w834174 h]
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases e : ∃ k₀, f k₀ = n ∧ h k₀ = m
  · obtain ⟨k₀, rfl, rfl⟩ := e
    rw [← F.w529629]
    exact H k₀ _ (w512847 _ z hz) (w202270 hz' (by tiles))
  · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = n} ∩ {k | h k = m}) fun k hk => e ⟨k, hk⟩,
      w905149]; exact zero_mem _
theorem w306721 (F : w478601 M I) (f : I → ℤ) (Z : M.Sub Unit) : F.w441683 f (F.w779923 (-f) Z) :=
    fun m _ hw =>
  w074739 (T := (v602622 (F.w779923 (-f) Z)).comap (F.p {k | f k = m})) (fun n z hz hz' => by
    rw [Submodule.mem_comap, F.w529629]
    by_cases e : m = -n
    · rw [w686579 hz' (B' := {k | (-f) k = n}) (by tiles)]; exact w357954 hz hz'
    · rw [Set.eq_empty_of_forall_notMem (s := {k | f k = m} ∩ {k | (-f) k = n}) (by tiles), w905149]
      exact zero_mem _) hw
theorem w292670 (F : w478601 M I) (f : I → ℤ) (A : Set I) : F.w779923 f (F.E A) = F.E A :=
  w919496.w088851 (w053260 fun _ _ hz _ => w202270 hz fun _ hk _ => hk) (F.w946286 f _).ge
theorem w754616 (F : w478601 M I) (f : I → ℤ) (Z : M.Sub Unit) (n : ℤ) :
    val (F.w779923 f Z ⊓ F.E {k | n ≤ f k}) = val (Z ⊓ F.E {k | n ≤ f k}) := by
  rw [← F.w946286 f (Z ⊓ _)]
  refine congrArg val (le_antisymm (w876561 fun w hw => ?_)
    (le_inf (F.w826480 f inf_le_left) ((F.w826480 f inf_le_right).trans (F.w292670 f _).le)))
  have := w074739 (T := (v602622 (F.w779923 f (Z ⊓ F.E {k | n ≤ f k}))).comap (F.p {k | n ≤ f k}))
    (fun l z hz hz' => ?_) (w362631.1 hw).1
  · rwa [Submodule.mem_comap, F.w191126.1 (w362631.1 hw).2] at this
  rw [Submodule.mem_comap, F.w529629]
  by_cases hl : n ≤ l
  · rw [w686579 hz' (B' := {k | f k = l}) (by tiles)]
    exact w357954 (w362631.2 ⟨hz, w319274 (w689939 fun k (hk : l ≤ f k) => hl.trans hk) hz'⟩) hz'
  · rw [w400189 hz' (by tiles)]; exact zero_mem _
theorem w834841 (w512847 : F.w441683 h Z) (H : ∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) :
    F.w779923 f Z = F.w779923 g Z := by
  have key : ∀ {f g : I → ℤ}, (∀ k l, h k = h l → (f k ≤ f l ↔ g k ≤ g l)) → F.w779923 f Z ≤ F.w779923 g Z :=
    fun {f g} H => w687101 w512847 fun k₀ z hz hz' => by
      rw [w686579 hz' (B' := {k | g k = g k₀}) fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) => by
        have := H k k₀ hk.2; have := H k₀ k hk.2.symm; change f k = f k₀ ↔ g k = g k₀; omega]
      exact w357954 hz (w319274 (w689939 fun k (hk : f k₀ ≤ f k ∧ h k = h k₀) =>
        (H k₀ k hk.2.symm).1 hk.1) hz')
  exact le_antisymm (key H) (key fun k l e => (H k l e).symm)
theorem w619240 (hY : F.w441683 h Y) (H : ∀ k l, h k = h l → g k ≤ g l → f k ≤ f l) :
    F.w779923 g (F.w779923 f Y) = F.w779923 g Y := by
  refine (w919496.w088851 (w687101 hY fun k₀ z hz hz' => ?_)
    (le_of_eq (by rw [w946286, w946286, w946286]))).symm
  have hw := w357954 (f := f) hz
    (w319274 (w689939 fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => H k₀ k hk.2.symm hk.1) hz')
  have := w357954 (f := g) hw (w202270 hz' fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) _ => hk.1)
  rwa [F.w529629, w686579 hz' (B' := {k | g k = g k₀}) fun k (hk : g k₀ ≤ g k ∧ h k = h k₀) => by
    have := H k k₀ hk.2; have := H k₀ k hk.2.symm
    change g k = g k₀ ∧ f k = f k₀ ↔ g k = g k₀; omega] at this
theorem w547565 (hY : F.w441683 h Y) (H : ∀ k ∉ B, ∀ l, h l = h k → g l ≤ g k → f l ≤ f k) :
    w919496.v560712 (F.w779923 g (F.w779923 f Y)) (F.w779923 g Y) ≤ 4 * val (F.E B) := by
  let S : I → Finset I := fun k => Finset.univ.filter fun l => h l = h k ∧ g l ≤ g k
  have mem : ∀ {k l}, l ∈ S k ↔ h l = h k ∧ g l ≤ g k := by simp [S]
  let f' : I → ℤ := fun k => (S k).sup' ⟨k, mem.2 ⟨rfl, le_rfl⟩⟩ f
  have w305471 : ∀ k ∉ B, f k = f' k := fun k hk =>
    le_antisymm (Finset.le_sup' f (mem.2 ⟨rfl, le_rfl⟩))
    (Finset.sup'_le _ _ fun l hl => H k hk l (mem.1 hl).1 (mem.1 hl).2)
  rw [← w619240 (F := F) (f := f') hY fun k l e e' => Finset.sup'_le _ _ fun m hm =>
    Finset.le_sup' f (mem.2 ⟨(mem.1 hm).1.trans e, (mem.1 hm).2.trans e'⟩)]
  exact (F.w335195 g _ _).trans (F.w808376 w305471 Y)
end w478601
def w476332 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) : ℝ := ∑ n ∈ s, val (Z ⊓ x n)
theorem w198770 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Z : M.Sub Unit) :
    w476332 x s Z ≤ s.card * M.v296260 :=
  (Finset.sum_le_card_nsmul s _ _ fun n _ => w694147.w021539 (Z ⊓ x n)).trans_eq
    (nsmul_eq_mul _ _)
theorem w977257 (x : ℤ → M.Sub Unit) (s : Finset ℤ) (Y Z : M.Sub Unit) :
    w476332 x s Y - w476332 x s Z ≤ s.card * w919496.v560712 Y Z := by
  rw [w476332, w476332, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_card_nsmul s _ _ fun n _ => (le_abs_self _).trans
    ((w919496.w318761 _ _).trans (w919496.w899867 Y Z (x n)))).trans_eq (nsmul_eq_mul _ _)
namespace w478601
variable (F : w478601 M I) (f g : I → ℤ) (Z : M.Sub Unit) (s : Finset ℤ)
theorem w579862 (A : Set I) : F.w779923 g (Z ⊓ F.E A) ≤ F.w779923 g Z ⊓ F.E A :=
  le_inf (F.w826480 g inf_le_left) ((F.w826480 g inf_le_right).trans (F.w292670 g A).le)
theorem w453858 (A : ℤ → Set I) :
    w476332 (fun n => F.E (A n)) s Z ≤ w476332 (fun n => F.E (A n)) s (F.w779923 g Z) :=
  Finset.sum_le_sum fun n _ =>
    (F.w946286 g _).symm.le.trans (w919496.w472769 (F.w579862 g Z (A n)))
theorem w001179 :
    w476332 (fun n => F.E {k | n ≤ f k}) s (F.w779923 f Z) = w476332 (fun n => F.E {k | n ≤ f k}) s Z :=
  Finset.sum_congr rfl fun n _ => F.w754616 f Z n
theorem w155109 (n : ℤ) :
    (F.w779923 g (Z ⊓ F.E {k | n ≤ f k}) ⊔ F.E {k | n < f k}) ⊓ F.E {k | f k ≤ n} ≤
    F.w779923 g (F.v804236 f Z n) := by
  refine w876561 fun w hw => ?_
  obtain ⟨u, hu, v, w573381, rfl⟩ := w039789.1 (w362631.1 hw).1
  rw [← F.w191126.1 (w362631.1 hw).2, map_add, w400189 w573381 (by tiles), add_zero]
  refine Submodule.mem_comap.1
    (w074739 (T := (v602622 (F.w779923 g (F.v804236 f Z n))).comap (F.p {k | f k ≤ n}))
    (fun l z hz hz' => ?_) hu)
  rw [Submodule.mem_comap, F.w529629, Set.inter_comm, ← F.w529629]
  exact w357954 (w323018.2 ⟨z, (w362631.1 hz).1, (w362631.1 hz).2,
    (w686579 (w362631.1 hz).2 (by tiles)).symm⟩) (w202270 hz' fun _ hk _ => hk)
theorem w890103 (hs : ∀ k, f k ∈ s) : w919496.v560712 (F.w779923 f (F.w779923 g Z)) (F.w779923 g (F.w779923 f Z)) ≤
    2 * (w476332 (fun n => F.E {k | n ≤ f k}) s (F.w779923 g Z) -
      w476332 (fun n => F.E {k | n ≤ f k}) s Z) := by
  have sub : ∀ t : Finset ℤ, w919496.rel (t.sup (F.v804236 f (F.w779923 g Z))) (F.w779923 g (F.w779923 f Z)) ≤
      ∑ n ∈ t, (val (F.w779923 g Z ⊓ F.E {k | n ≤ f k}) - val (Z ⊓ F.E {k | n ≤ f k})) := fun t => by
    refine Finset.induction_on t
      (by rw [Finset.sup_empty, Finset.sum_empty]; exact (w919496.w644840 bot_le).le)
      fun n t hn ih => ?_
    rw [Finset.sup_insert, Finset.sum_insert hn]
    refine (w919496.w055940 _ _ _).trans (add_le_add ?_ ih)
    have hX := (F.w155109 f g Z n).trans (F.w826480 g (le_iSup (F.v804236 f Z) n))
    refine (w919496.w895721 _ hX).trans ((w919496.w800780 _ _ _).trans
      ((w919496.w650781 _ _ _).trans_eq ?_))
    rw [w919496.rel, inf_eq_right.2 (F.w579862 g Z _), F.w946286]
  have h1 := sub s
  rw [← w366166 (F := F) (Z := F.w779923 g Z) hs, Finset.sum_sub_distrib] at h1
  have h2 := w919496.w557622 (F.w779923 f (F.w779923 g Z)) (F.w779923 g (F.w779923 f Z))
  simp only [w946286, sub_self] at h2
  simp only [w476332, w919496.w189959]
  linarith
end w478601
end w357961.w080701.v687446
