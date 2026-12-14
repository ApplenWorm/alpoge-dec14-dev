module

public import P.M64137
import P.M12953
import P.M71497
import P.M61581
import P.M63681

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

abbrev v176951 (I : Finset w656522) : Type := (n : I) → Fin (w855532.size (n : w656522))

def w731238 (I : Finset w656522) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → v176951 I // ∀ a, #{i | ω i = a} * Fintype.card (v176951 I) = 2 ^ j}

instance (I : Finset w656522) (j : ℕ) : Fintype (w731238 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset w656522) (j : ℕ) : DecidableEq (w731238 I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev w199009 (I : Finset w656522) (j : ℕ) : Type := Fin (2 ^ j) → Finset (v176951 I)

variable {I J : Finset w656522} {j : ℕ}

open Classical in
def v500975 (Y : v973332 w656522) (a : v176951 I) : Finset (v176951 I) := univ.filter fun b => Y (v973109 I a) (v973109 I b)

def w731238.w501155 (Y : v973332 w656522) (ω : w731238 I j) : w199009 I j := fun i => v500975 Y (ω.1 i)

def w856124 (Y : v973332 w656522) (I : Finset w656522) (j : ℕ) : ℝ :=
  Real.log #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j))

def w156585 (I : Finset w656522) (j : ℕ) : ℝ := Real.log (Fintype.card (w731238 I j))

def v489123 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def w514920 (x : w142571 w656522) (I : Finset w656522) (j : ℕ) : ℝ := v489123 j / 2 * ∫ t in Set.Ioi (0 : ℝ), w856124 (x t) I j

def w947874 (x : w142571 w656522) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem w731238.v944768 (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) (a : v176951 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (v176951 I) = 2 ^ j := w631040.w089917.w651775 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (w731238 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.v944768 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem w731238.w444404 (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem w731238.w817483 (Y : v973332 w656522) (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) :
    (g • ω).w501155 Y = fun i => ω.w501155 Y (g⁻¹ i) := rfl

theorem w731238.w610613 (h : I ⊆ J) (ω : w731238 J j) (a : v176951 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (v176951 I) = 2 ^ j :=
  w631040.w089917.map ω.2 (w631040.w657206 h fun n : w656522 => Fin (w855532.size n)) a

def w731238.v163401 (h : I ⊆ J) (ω : w731238 J j) : w731238 I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.w610613 h⟩

private theorem w024311 : Fintype.card (v176951 I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem w287006 (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (v176951 I) := by
  rw [Fintype.card_fin, w024311, ← pow_add, Nat.sub_add_cancel h]

private theorem v382659 (a : v176951 I) (n : I) : v973109 I a n = a n := dite_eq_left n.2

private theorem v640090 : Function.Injective (v973109 I : v176951 I → v257026 w656522) := fun a b e =>
  funext fun n => by rw [← v382659 a, e, v382659]

private theorem w001036 {Y : v973332 w656522} {a b : v176951 I} : v500975 Y a = v500975 Y b ↔ Y (v973109 I a) (v973109 I b) := by
  simp only [v500975, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem w731238.w403292 {Y : v973332 w656522} {ω ω' : w731238 I j} :
    ω.w501155 Y = ω'.w501155 Y ↔ ∀ i, Y (v973109 I (ω.1 i)) (v973109 I (ω'.1 i)) := by
  simp only [funext_iff, w731238.w501155, w001036]

theorem w731238.v221347 (h : #I ≤ j) : Nonempty (w731238 I j) := by
  obtain ⟨ω, hω⟩ := w631040.w558600 (w287006 h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (w731238 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := w631040.w089917.w747875 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem w563432 {x : w142571 w656522} (hx : x.v818032) : ∃ E, w947874 x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : v973332 w656522) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra w713276
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have w108786 : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => w713276 <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, w108786⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ w108786
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem w947874.mono {x : w142571 w656522} {E E' : Finset ℝ} (h : w947874 x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    w947874 x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem w731238.w899790 : Function.Injective (w731238.w501155 ⊥ : w731238 I j → w199009 I j) :=
  fun _ _ e => Subtype.ext (funext fun i => v640090 (w731238.w403292.1 e i))

theorem w731238.w622120 {Y Y' : v973332 w656522} (h : Y ≤ Y') {ω ω' : w731238 I j} (e : ω.w501155 Y = ω'.w501155 Y) :
    ω.w501155 Y' = ω'.w501155 Y' :=
  w731238.w403292.2 fun i => h (w731238.w403292.1 e i)

theorem w731238.w287119 (h : I ⊆ J) {Y : v973332 w656522} (hY : Y.w662836 I) (ω ω' : w731238 J j) :
    ω.w501155 Y = ω'.w501155 Y ↔ (ω.v163401 h).w501155 Y = (ω'.v163401 h).w501155 Y := by
  have hres (η : w731238 J j) (i) : Y (v973109 J (η.1 i)) (v973109 I ((η.v163401 h).1 i)) :=
    hY (w359708.w947243.2 fun n hn => (v382659 _ ⟨n, h hn⟩).trans (v382659 ((η.v163401 h).1 i) ⟨n, hn⟩).symm)
  simp only [w731238.w403292]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem w874901 : w856124 ⊤ I j = 0 := by
  have h : #(univ.image (w731238.w501155 ⊤ : w731238 I j → w199009 I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact w731238.w403292.2 fun _ => trivial
  rw [w856124]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem w850303 (I : Finset w656522) : ∃ C : ℝ, ∀ (Y : v973332 w656522) (j : ℕ), #I ≤ j →
    |w856124 Y I j - 2 ^ j * w536605 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (v176951 I), fun Y j hj => ?_⟩
  have h := w631040.w999975 (by positivity) (w287006 hj) (v500975 Y : v176951 I → Finset (v176951 I))
  have w833458 : (w631040.w395860 (Fin (2 ^ j)) (v176951 I) (2 ^ j)).image (v500975 Y ∘ ·) =
      univ.image (w731238.w501155 Y : w731238 I j → w199009 I j) := by
    ext z
    simp only [mem_image, w631040.w390309, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have w394419 (a : v176951 I) : ({b | v500975 Y b = v500975 Y a} : Finset (v176951 I)) = v500975 Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, w001036]
    simp only [v500975, mem_filter, mem_univ, true_and]
  have w463900 : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, w833458] at h
  simp only [w394419, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem w117853 {x : w142571 w656522} (hx : x.v818032) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : w947874 x (univ.image fun α : Fin n => e α.succ)) (I : Finset w656522) (j : ℕ) :
    w514920 x I j = v489123 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * w856124 (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have w424931 (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [w514920, ← h0, (w631040.w190609 e he.monotone (fun α => w856124 (x (e α.succ)) I j)
    (fun α t ht => by rw [w424931 α t ht]) fun t ht => by rw [htop t ht, w874901]).2]

theorem w911203 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → v973332 w656522) (hY : Monotone Y) (h0 : Y 0 ≤ w253013 I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : w731238 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = w856124 (Y i.castSucc) I j - w856124 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.w501155 (Y m) = ω'.w501155 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := w731238.v221347 hj
  have hinv (m) : w631040.v306242 (Equiv.Perm (Fin (2 ^ j))) (w731238.w501155 (Y m) : w731238 I j → w199009 I j) :=
    fun g ω ω' => by
      simp only [w731238.w403292, w731238.w444404]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (w731238.w501155 (Y 0) : w731238 I j → w199009 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (v382659 _ n).symm.trans <|
      (w359708.w947243.1 (h0 (w731238.w403292.1 e i)) n n.2).trans (v382659 _ n)
  obtain ⟨n, e, hn, he⟩ := w631040.w911203 (fun m => (w731238.w501155 (Y m) : w731238 I j → w199009 I j)) hinv
    (fun i _ _ => w731238.w622120 (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => w731238.w403292.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (w731238.w501155 (Y m) : w731238 I j → w199009 I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have w143865 : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [w856124, w856124, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 w143865) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem w145184 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (v176951 I), ∀ a, v973109 I (τ a) = g (v973109 I a) := by
  let f (a : v176951 I) : v176951 I := fun n => g (v973109 I a) n
  have hf (a) : v973109 I (f a) = g (v973109 I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact v382659 (f a) ⟨n, hn⟩
    · rw [w359708.w741378.1 (hg.1 _) n hn, v973109, v973109, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => v640090 (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem w017704 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : w731238 I j ≃ w731238 I j, ∀ (Y : v973332 w656522) ω ω',
      (e ω).w501155 (Y.move g) = (e ω').w501155 (Y.move g) ↔ ω.w501155 Y = ω'.w501155 Y := by
  obtain ⟨τ, hτ⟩ := w145184 hg
  let act (σ : Equiv.Perm (v176951 I)) (ω : w731238 I j) : w731238 I j := ⟨fun i => σ (ω.1 i), w631040.w089917.w892979 ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [w731238.w403292, w731238.w403292]
  refine forall_congr' fun i => ?_
  change (Y.move g) (v973109 I (τ (ω.1 i))) (v973109 I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, w359708.w863001, g.symm_apply_apply, g.symm_apply_apply]

theorem w880906 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  w359708.w880906 hg h

end w357961.v174784
