import Mathlib
set_option autoImplicit false
noncomputable section
namespace w399838.B.w529675
open Set Pointwise

variable {G A : Type} [Group G] [MulAction G A]
section
variable (C S : Set A → Prop) (K : ℕ → Set A → Prop)
def w508236 (W : Set A) : Prop := C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def v157470 (W : Set A) : Set ℕ := {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, w508236 C (c i) ∧ c i ⊆ W}
def w309973 (W : Set A) : ℤ := (sInf {m | ∃ Y, S Y ∧ W ⊆ Y ∧ sSup (v157470 C Y) = m} : ℕ) - ((sSup (v157470 C W) : ℕ) : ℤ)
def v522024 (V W : Set A) : Prop := w508236 C W ∧ W ⊆ V ∧ ∀ W', w508236 C W' → W ⊂ W' → W' ⊆ V → w309973 C S W < w309973 C S W'
def w287712 (F : ℕ → ℕ) : Prop := ∀ V, C V → (∃ δ, K δ V) ∧ ∀ δ, K δ V → {W | v522024 C S V W}.Finite ∧ {W | v522024 C S V W}.ncard ≤ F δ ∧
  ∀ W, v522024 C S V W → ∃ Z, K (F δ) Z ∧ Maximal (fun Y => w508236 C Y ∧ Y ⊆ Z) W
structure w873598 : Prop where
  w484959 : ∀ {δ V}, K δ V → C V
  w292559 : ∀ {V}, C V → ∃ δ, K δ V
  km : ∀ {δ δ' V}, δ ≤ δ' → K δ V → K δ' V
end
def w557745 (Λ : Subgroup G) (W : Set A) : Set A := {y | ∃ γ ∈ Λ, ∃ y' ∈ W, y = γ • y'}
structure w297251 (Λ : Subgroup G) (T : Finset G) (j : ℕ) (C C' S S' : Set A → Prop) (K K' : ℕ → Set A → Prop) : Prop where
  c : w873598 C K
  c' : w873598 C' K'
  emp : C ∅
  un : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, C Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  t : ∀ t ∈ T, t ∈ Λ
  fin : ∀ γ ∈ Λ, ∃ t ∈ T, ∀ Y, C Y → γ • Y = t • Y
  w219224 : ∀ {δ V}, K' δ V → K δ V
  w492569 : ∀ {δ} {𝒱 : Set (Set A)}, 𝒱.Nonempty → (∀ V ∈ 𝒱, K δ V) → K δ (⋂₀ 𝒱)
  w488808 : ∀ {δ V}, K δ V → (∀ γ ∈ Λ, K δ (γ • V)) ∧ K' (j * δ) (w557745 Λ V)
  inv : ∀ {V}, C' V → w557745 Λ V ⊆ V
  sp : ∀ Y, S' Y ↔ ∃ Y₀, S Y₀ ∧ Y = w557745 Λ Y₀
  w537118 : ∀ {Y}, S Y → C Y ∧ ∀ γ ∈ Λ, S (γ • Y)
variable {Λ : Subgroup G} {T : Finset G} {j δ : ℕ} {C C' S S' : Set A → Prop} {K K' : ℕ → Set A → Prop} {V W W' Y Z : Set A} {γ : G} {F F' : ℕ → ℕ}
theorem w287712.mono (c : w873598 C K) (h : w287712 C S K F) (l : ∀ δ, F δ ≤ F' δ) : w287712 C S K F' := fun V a => ⟨(h V a).1, fun δ b =>
  have := (h V a).2 δ b; ⟨this.1, this.2.1.trans (l δ), fun W o => (this.2.2 W o).imp fun _ z => ⟨c.km (l δ) z.1, z.2⟩⟩⟩
theorem w919389 : W ⊆ w557745 Λ W := fun x h => ⟨1, one_mem _, x, h, (one_smul _ _).symm⟩
theorem w689640 (h : W ⊆ Y) : w557745 Λ W ⊆ w557745 Λ Y := fun _ ⟨γ, a, y, b, e⟩ => ⟨γ, a, y, h b, e⟩
theorem w207126 (g : γ ∈ Λ) : w557745 Λ (γ • W) = w557745 Λ W := Subset.antisymm (by
  rintro _ ⟨μ, a, _, ⟨y, b, rfl⟩, rfl⟩; exact ⟨μ * γ, mul_mem a g, y, b, (mul_smul _ _ _).symm⟩) (by
  rintro _ ⟨μ, a, y, b, rfl⟩; exact ⟨μ * γ⁻¹, mul_mem a (inv_mem g), _, smul_mem_smul_set b, by simp [mul_smul]⟩)
theorem v042732 {t : G} (e : w557745 Λ Y ⊆ Y) (u : t⁻¹ * γ ∈ Λ) : γ • Y = t • Y := by
  rw [← mul_inv_cancel_left t γ, mul_smul]
  exact congrArg _ (((w919389.trans_eq (w207126 u)).trans e).antisymm (subset_smul_set_iff.2 ((w919389.trans_eq (w207126 (inv_mem u))).trans e)))
namespace w297251
variable (q : w297251 Λ T j C C' S S' K K')
include q
theorem w032096 (g : γ ∈ Λ) (h : C Y) : C (γ • Y) := (q.c.w292559 h).elim fun _ k => q.c.w484959 ((q.w488808 k).1 γ g)
theorem co (h : C Y) : C' (w557745 Λ Y) := (q.c.w292559 h).elim fun _ k => q.c'.w484959 (q.w488808 k).2
theorem v337716 (h : C' Y) : C Y := (q.c'.w292559 h).elim fun _ k => q.c.w484959 (q.w219224 k)
theorem v722287 (h : C Y) (k : C Z) : C (Y ∩ Z) := by
  obtain ⟨a, h⟩ := q.c.w292559 h
  obtain ⟨b, k⟩ := q.c.w292559 k
  rw [← sInter_pair]
  exact q.c.w484959 (q.w492569 (δ := max a b) (insert_nonempty _ _) (by
    rintro _ (rfl | rfl); exacts [q.c.km (le_max_left a b) h, q.c.km (le_max_right a b) k]))
theorem w996693 (w : w508236 C W) (h : C Y) (l : W ⊆ w557745 Λ Y) : ∃ t ∈ T, W ⊆ t • Y := by
  classical
  have : ∀ s ⊆ T, C (⋃ t ∈ s, t • Y) ∧ (W ⊆ ⋃ t ∈ s, t • Y → ∃ t ∈ T, W ⊆ t • Y) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ⟨q.emp, fun e => (w.2.1.ne_empty e).elim⟩
    | insert a s _ ih =>
      intro m
      rw [Finset.insert_subset_iff] at m
      rw [Finset.set_biUnion_insert]
      have c := q.w032096 (q.t a m.1) h
      exact ⟨q.un _ _ c (ih m.2).1, fun l => (w.2.2 _ _ c (ih m.2).1 l).elim (fun l => ⟨a, m.1, l⟩) (ih m.2).2⟩
  refine (this T subset_rfl).2 (l.trans ?_)
  rintro _ ⟨γ, g, y, b, rfl⟩
  obtain ⟨t, m, e⟩ := q.fin γ g
  exact mem_biUnion m (e Y h ▸ smul_mem_smul_set b)
theorem w609940 (g : γ ∈ Λ) (h : C Y) (l : Y ⊆ γ • Y) : γ • Y ⊆ Y := by
  obtain ⟨_, ⟨μ, m, rfl⟩, k⟩ := q.wf ((· • Y) '' (Λ : Set G)) ⟨_, γ, g, rfl⟩ (by rintro _ ⟨μ, m, rfl⟩; exact q.w032096 m h)
  have := k ⟨μ * γ⁻¹, mul_mem m (inv_mem g), mul_smul _ _ _⟩ (smul_set_mono (subset_smul_set_iff.1 l))
  exact smul_set_subset_iff_subset_inv_smul_set.2 (smul_set_subset_smul_set_iff.1 this)
theorem w088739 (g : γ ∈ Λ) (w : w508236 C W) : w508236 C (γ • W) := ⟨q.w032096 g w.1, w.2.1.smul_set, fun Y Z a b l => by
  simp only [smul_set_subset_iff_subset_inv_smul_set, smul_set_union] at l ⊢
  exact w.2.2 _ _ (q.w032096 (inv_mem g) a) (q.w032096 (inv_mem g) b) l⟩
theorem sbo (w : w508236 C W) : w508236 C' (w557745 Λ W) := ⟨q.co w.1, w.2.1.mono w919389, fun _ _ a b l =>
  (w.2.2 _ _ (q.v337716 a) (q.v337716 b) (w919389.trans l)).imp (fun l => (w689640 l).trans (q.inv a)) fun l => (w689640 l).trans (q.inv b)⟩
theorem inj (w : w508236 C W') (h : C W) (l : W ⊆ W') (o : w557745 Λ W' ⊆ w557745 Λ W) : W' ⊆ W :=
  (q.w996693 w h (w919389.trans o)).elim fun t k => k.2.trans (q.w609940 (q.t t k.1) h (l.trans k.2))
theorem v269580 (w : w508236 C W') (h : C W) (l : W ⊂ W') : w557745 Λ W ⊂ w557745 Λ W' := ⟨w689640 l.1, fun o => l.2 (q.inj w h l.1 o)⟩
theorem v387518 (w : w508236 C' W) : ∃ Y, w508236 C Y ∧ w557745 Λ Y = W := by
  obtain ⟨Y, ⟨a, rfl⟩, m⟩ := q.wf {Y | C Y ∧ w557745 Λ Y = W} ⟨W, q.v337716 w.1, (q.inv w.1).antisymm w919389⟩ fun _ => And.left
  have k : ∀ Z, C Z → w557745 Λ Y ⊆ w557745 Λ (Y ∩ Z) → Y ⊆ Z := fun Z c l =>
    (m ⟨q.v722287 a c, (w689640 inter_subset_left).antisymm l⟩ inter_subset_left).trans inter_subset_right
  refine ⟨Y, ⟨a, w.2.1.elim fun _ ⟨_, _, y, b, _⟩ => ⟨y, b⟩, fun Z Z' c c' l =>
    (w.2.2 _ _ (q.co (q.v722287 a c)) (q.co (q.v722287 a c')) ?_).imp (k Z c) (k Z' c')⟩, rfl⟩
  exact fun _ ⟨γ, g, y, b, e⟩ => (l b).imp (fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩) fun z => ⟨γ, g, y, ⟨b, z⟩, e⟩
theorem w807418 (w : w508236 C' W) (h : C Y) (l : W ⊆ w557745 Λ Y) : ∃ y, w508236 C y ∧ y ⊆ Y ∧ w557745 Λ y = W := by
  obtain ⟨y, a, rfl⟩ := q.v387518 w
  obtain ⟨t, m, b⟩ := q.w996693 a h (w919389.trans l)
  exact ⟨_, q.w088739 (inv_mem (q.t t m)) a, subset_smul_set_iff.1 b, w207126 (inv_mem (q.t t m))⟩
theorem w580768 (h : C Y) : v157470 C' (w557745 Λ Y) = v157470 C Y := by
  have : ∀ n (d : Fin n → Set A) Y, C Y → Monotone d → (∀ i, w508236 C' (d i) ∧ d i ⊆ w557745 Λ Y) →
      ∃ c : Fin n → Set A, Monotone c ∧ ∀ i, (w508236 C (c i) ∧ c i ⊆ Y) ∧ w557745 Λ (c i) = d i := fun n => by
    induction n with
    | zero => exact fun d _ _ m _ => ⟨d, m, fun i => i.elim0⟩
    | succ n ih =>
      intro d Y h m s
      obtain ⟨y, a, b, e⟩ := q.w807418 (s (.last n)).1 h (s _).2
      obtain ⟨c, c1, c2⟩ := ih (d ∘ Fin.castSucc) y a.1 (m.comp Fin.strictMono_castSucc.monotone) fun i => ⟨(s _).1, e ▸ m (Fin.le_last _)⟩
      refine ⟨Fin.snoc c y, fun i l k => ?_, fun i => ?_⟩
      · induction l using Fin.lastCases <;> induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [le_rfl, (c2 _).1.2, absurd k (Fin.castSucc_lt_last _).not_ge, c1 (Fin.castSucc_le_castSucc_iff.1 k)]
      · induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exacts [⟨⟨a, b⟩, e⟩, ⟨⟨(c2 _).1.1, (c2 _).1.2.trans b⟩, (c2 _).2⟩]
  refine Subset.antisymm (fun m ⟨d, a, b⟩ => ?_) fun m ⟨c, a, b⟩ =>
    ⟨fun i => w557745 Λ (c i), fun i l k => q.v269580 (b l).1 (b i).1.1 (a k), fun i => ⟨q.sbo (b i).1, w689640 (b i).2⟩⟩
  obtain ⟨c, c1, c2⟩ := this _ d Y h a.monotone b
  exact ⟨c, c1.strictMono_of_injective fun i l e => a.injective (by rw [← (c2 i).2, e, (c2 l).2]), fun i => (c2 i).1⟩
theorem w873941 (w : w508236 C W) : w309973 C' S' (w557745 Λ W) = w309973 C S W := by
  rw [w309973, w309973, q.w580768 w.1]
  congr 3
  refine Subset.antisymm ?_ fun m ⟨Y, a, b, e⟩ => ⟨_, (q.sp _).2 ⟨Y, a, rfl⟩, w689640 b, by rwa [q.w580768 (q.w537118 a).1]⟩
  rintro _ ⟨_, a', b, rfl⟩
  obtain ⟨Y, a, rfl⟩ := (q.sp _).1 a'
  obtain ⟨t, m, b⟩ := q.w996693 w (q.w537118 a).1 (w919389.trans b)
  exact ⟨_, (q.w537118 a).2 t (q.t t m), b, by rw [← q.w580768 (q.w032096 (q.t t m) (q.w537118 a).1), w207126 (q.t t m)]⟩
theorem w091031 (k : K δ V) {B : Finset G} (l : B ⊆ T) (n : B.Nonempty) : K δ (⋂₀ ((· • V) '' (B : Set G))) :=
  q.w492569 (n.to_set.image _) (by rintro _ ⟨t, m, rfl⟩; exact (q.w488808 k).1 t (q.t t (l m)))
theorem v233583 (k : K δ V) (w : w508236 C W) (l : W ⊆ V) : ∃ B ⊆ T, B.Nonempty ∧ W ⊆ ⋂₀ ((· • V) '' (B : Set G)) ∧
    ∀ Y, w508236 C' Y → w557745 Λ W ⊆ Y → Y ⊆ w557745 Λ (⋂₀ ((· • V) '' (B : Set G))) → ∃ y, w508236 C y ∧ W ⊆ y ∧ y ⊆ V ∧ w557745 Λ y = Y := by
  classical
  have a : ∀ γ ∈ Λ, W ⊆ γ • V → γ • V ∈ (· • V) '' (T.filter (W ⊆ · • V) : Set G) := fun γ g l => (q.fin γ g).elim fun t m =>
    ⟨t, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨m.1, m.2 V (q.c.w484959 k) ▸ l⟩), (m.2 V (q.c.w484959 k)).symm⟩
  have o := a 1 (one_mem _) (by rwa [one_smul])
  have n : (T.filter (W ⊆ · • V)).Nonempty := o.imp fun _ => And.left
  have c := q.c.w484959 (q.w091031 k (Finset.filter_subset _ _) n)
  refine ⟨_, Finset.filter_subset _ _, n, subset_sInter (by rintro _ ⟨t, m, rfl⟩; exact (Finset.mem_filter.1 m).2), fun Y s b d => ?_⟩
  obtain ⟨y, w223984, rfl⟩ := q.v387518 s
  obtain ⟨t, m, e⟩ := q.w996693 w w223984.1 (w919389.trans b)
  obtain ⟨μ, m', e'⟩ := q.w996693 (q.w088739 (q.t t m) w223984) c (w919389.trans ((w207126 (q.t t m)).trans_subset d))
  refine ⟨_, q.w088739 (q.t t m) w223984, e, e'.trans ((q.w609940 (q.t μ m') c (subset_smul_set_iff.2 (subset_sInter ?_))).trans
    ((sInter_subset_of_mem o).trans_eq (one_smul _ _))), w207126 (q.t t m)⟩
  rintro _ ⟨u, z, rfl⟩
  rw [← subset_smul_set_iff, ← mul_smul]
  exact sInter_subset_of_mem (a _ (mul_mem (q.t μ m') (q.t u (Finset.mem_filter.1 z).1))
    (((e.trans e').trans (smul_set_mono (sInter_subset_of_mem ⟨u, z, rfl⟩))).trans_eq (mul_smul _ _ _).symm))
theorem up (w630743 : 0 < j) (h : w287712 C S K F) : w287712 C' S' K' fun δ => j * F δ := fun V v => ⟨q.c'.w292559 v, fun δ k => by
  obtain ⟨h1, h2, h3⟩ := (h V (q.v337716 v)).2 δ (q.w219224 k)
  have l : {W | v522024 C' S' V W} ⊆ w557745 Λ '' {W | v522024 C S V W} := fun W o => by
    obtain ⟨y, a, rfl⟩ := q.v387518 o.1
    exact ⟨y, ⟨a, w919389.trans o.2.1, fun W' b c d => q.w873941 a ▸ q.w873941 b ▸ o.2.2 _ (q.sbo b) (q.v269580 b a.1 c) ((w689640 d).trans (q.inv v))⟩, rfl⟩
  refine ⟨(h1.image _).subset l, (((ncard_le_ncard l (h1.image _)).trans (ncard_image_le h1)).trans h2).trans (Nat.le_mul_of_pos_left _ w630743),
    fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := l o
  obtain ⟨Z, z, m⟩ := h3 y a
  obtain ⟨B, w747348, w583709, w462446, w810668⟩ := q.v233583 z a.1 m.1.2
  refine ⟨_, (q.w488808 (q.w091031 z w747348 w583709)).2, ⟨o.1, w689640 w462446⟩, fun Y c d => ?_⟩
  obtain ⟨u, u1, w780697, w991243, rfl⟩ := w810668 Y c.1 d c.2
  exact w689640 (m.2 ⟨u1, w991243⟩ w780697)⟩
theorem v105279 (h : w287712 C' S' K' F) : w287712 C S K fun δ => 2 ^ T.card * (T.card * F (j * δ)) := fun V v => ⟨q.c.w292559 v, fun δ k => by
  classical
  have H := fun B l n => have := (q.w488808 (q.w091031 (B := B) k l n)).2; (h _ (q.c'.w484959 this)).2 _ this
  have a : ∀ W, v522024 C S V W → ∃ B ⊆ T, B.Nonempty ∧ v522024 C' S' (w557745 Λ (⋂₀ ((· • V) '' (B : Set G)))) (w557745 Λ W) := fun W o => by
    obtain ⟨B, w747348, w583709, w462446, w810668⟩ := q.v233583 k o.1 o.2.1
    refine ⟨B, w747348, w583709, q.sbo o.1, w689640 w462446, fun Y c d e => ?_⟩
    obtain ⟨u, u1, w780697, w991243, rfl⟩ := w810668 Y c d.1 e
    rw [q.w873941 o.1, q.w873941 u1]
    exact o.2.2 u u1 ⟨w780697, fun z => d.2 (w689640 z)⟩ w991243
  choose! f f1 f2 using fun W => q.v387518 (W := W)
  choose! s hs using fun B l n => (H B l n).1.exists_finset_coe
  have l : {W | v522024 C S V W} ⊆ (T.powerset.filter (·.Nonempty)).biUnion fun B => T.image₂ (fun t W => t • f W) (s B) := fun W o => by
    obtain ⟨B, w747348, w583709, w462446⟩ := a W o
    obtain ⟨t, m, e⟩ := q.w996693 o.1 (f1 _ w462446.1).1 (w919389.trans_eq (f2 _ w462446.1).symm)
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 w747348, w583709⟩, Finset.mem_image₂.2 ⟨t, m, _,
      (hs B w747348 w583709).ge w462446, (q.inj (q.w088739 (q.t t m) (f1 _ w462446.1)) o.1.1 e ((w207126 (q.t t m)).trans (f2 _ w462446.1)).subset).antisymm e⟩⟩)
  refine ⟨(Finset.finite_toSet _).subset l, ((ncard_le_ncard l).trans_eq (ncard_coe_finset _)).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun B m =>
    (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul_left _ ?_)).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq
      (Finset.card_powerset T)))), fun W o => ?_⟩
  · rw [Finset.mem_filter, Finset.mem_powerset] at m
    rw [← ncard_coe_finset, hs B m.1 m.2]
    exact (H B m.1 m.2).2.1
  obtain ⟨B, w747348, w583709, w462446⟩ := a W o
  obtain ⟨Z, z, m⟩ := (H B w747348 w583709).2.2 _ w462446
  exact ⟨Z, q.c.km ((Nat.le_mul_of_pos_left _ (w583709.mono w747348).card_pos).trans (Nat.le_mul_of_pos_left _ (by positivity))) (q.w219224 z),
    ⟨o.1, w919389.trans m.1.2⟩, fun Y c d => q.inj c.1 o.1.1 d (m.2 ⟨q.sbo c.1, (w689640 c.2).trans (q.inv (q.c'.w484959 z))⟩ (w689640 d))⟩⟩
end w297251

theorem v537254 {H Γ Λ : Subgroup G} {T T' : Finset G} (h : ∀ γ ∈ H, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) (h' : ∀ γ ∈ H, ∃ t ∈ T', t⁻¹ * γ ∈ Λ) :
    ∃ (N : Subgroup G) (U : Finset G), N ≤ Γ ∧ N ≤ Λ ∧ (∀ γ ∈ H, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) ∧ U.card ≤ (T.card * T'.card).factorial ∧
      ∀ γ ∈ H, ∃ t ∈ U, t⁻¹ * γ ∈ N := by
  classical
  let P := (Γ ⊓ Λ).subgroupOf H
  choose! r r1 r2 using h
  choose! r' w047157 w095221 using h'
  have i : Function.Injective fun x : H ⧸ P => ((⟨_, r1 _ x.out.2⟩, ⟨_, w047157 _ x.out.2⟩) : T × T') := fun x y e => by
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at e
    rw [← x.out_eq', ← y.out_eq', QuotientGroup.eq]
    exact ⟨by simpa [e.1, mul_assoc] using mul_mem (inv_mem (r2 _ x.out.2)) (r2 _ y.out.2),
      by simpa [e.2, mul_assoc] using mul_mem (inv_mem (w095221 _ x.out.2)) (w095221 _ y.out.2)⟩
  have := Fintype.ofInjective _ i
  let φ := MulAction.toPermHom H (H ⧸ P)
  have l : φ.ker.map H.subtype ≤ Γ ⊓ Λ := Subgroup.map_le_iff_le_comap.2 (P.normalCore_eq_ker ▸ P.normalCore_le)
  refine ⟨_, Finset.univ.image fun σ => (Function.invFun φ σ).1, l.trans inf_le_left, l.trans inf_le_right, ?_, Finset.card_image_le.trans ?_,
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (φ ⟨γ, g⟩)), (Function.invFun φ (φ ⟨γ, g⟩))⁻¹ * ⟨γ, g⟩, ?_, rfl⟩⟩
  · rintro γ g _ ⟨β, b, rfl⟩
    exact ⟨_, φ.normal_ker.conj_mem β b ⟨γ, g⟩, rfl⟩
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.factorial_le (by simpa using Fintype.card_le_of_injective _ i)
  · show φ _ = 1
    rw [map_mul, map_inv, Function.invFun_eq (f := φ) ⟨_, rfl⟩, inv_mul_cancel]
end w399838.B.w529675
