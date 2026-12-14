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
instance (I : Finset w656522) (j : ℕ) : DecidableEq (w731238 I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev w199009 (I : Finset w656522) (j : ℕ) : Type := Fin (2 ^ j) → Finset (v176951 I)

variable {I J : Finset w656522} {j : ℕ}

open Classical in
def v500975 (Y : v973332 w656522) (a : v176951 I) : Finset (v176951 I) :=
  univ.filter fun b => Y (v973109 I a) (v973109 I b)

def w731238.w501155 (Y : v973332 w656522) (ω : w731238 I j) : w199009 I j := fun i => v500975 Y (ω.1 i)

def w856124 (Y : v973332 w656522) (I : Finset w656522) (j : ℕ) : ℝ :=
  Real.log #(univ.image (w731238.w501155 Y : w731238 I j → w199009 I j))

def w156585 (I : Finset w656522) (j : ℕ) : ℝ := Real.log (Fintype.card (w731238 I j))

def v489123 (j : ℕ) : ℝ := √(2 / 2 ^ j)

def w514920 (x : w142571 w656522) (I : Finset w656522) (j : ℕ) : ℝ :=
  v489123 j / 2 * ∫ t in Set.Ioi (0 : ℝ), w856124 (x t) I j

def w947874 (x : w142571 w656522) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem w731238.v944768 (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) (a : v176951 I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (v176951 I) = 2 ^ j :=
  w631040.w089917.w651775 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (w731238 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.v944768 g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem w731238.w444404 (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem w731238.w817483 (Y : v973332 w656522) (g : Equiv.Perm (Fin (2 ^ j))) (ω : w731238 I j) :
    (g • ω).w501155 Y = fun i => ω.w501155 Y (g⁻¹ i) := rfl

theorem w731238.w610613 (h : I ⊆ J) (ω : w731238 J j) (a : v176951 I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (v176951 I) = 2 ^ j :=
  w631040.w089917.map (A := v176951 J) (B := v176951 I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (w631040.w657206 (X := fun n : w656522 => Fin (w855532.size n)) h) a

def w731238.v163401 (h : I ⊆ J) (ω : w731238 J j) : w731238 I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.w610613 h⟩

private theorem w287006 (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (v176951 I) := by
  have : ∀ n : I, Fintype.card (Fin (w855532.size (n : w656522))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem v382659 (a : v176951 I) (n : I) : v973109 I a n = a n := by
  simp [v973109]

private theorem v640090 : Function.Injective (v973109 I : v176951 I → v257026 w656522) :=
  fun a b h => funext fun n => by simpa [v382659] using congrFun h n

private theorem w001036 {Y : v973332 w656522} {a b : v176951 I} :
    v500975 Y a = v500975 Y b ↔ Y (v973109 I a) (v973109 I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ v500975 Y b := by simp [v500975]
    rw [← h] at hb
    simpa [v500975] using hb
  · ext c
    simp only [v500975, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem w731238.w403292 {Y : v973332 w656522} {ω ω' : w731238 I j} :
    ω.w501155 Y = ω'.w501155 Y ↔ ∀ i, Y (v973109 I (ω.1 i)) (v973109 I (ω'.1 i)) := by
  simp only [w731238.w501155, funext_iff, w001036]

theorem w731238.v221347 (h : #I ≤ j) : Nonempty (w731238 I j) := by
  obtain ⟨ω, hω⟩ := w631040.w558600 (w287006 h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (w731238 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := w631040.w089917.w747875 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem w563432 {x : w142571 w656522} (hx : x.v818032) : ∃ E, w947874 x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun w713276 => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have w108786 : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact w713276 (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact w713276 (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, w108786⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ w108786
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem w947874.mono {x : w142571 w656522} {E E' : Finset ℝ} (h : w947874 x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : w947874 x E' :=
  ⟨h', fun s t hs hst w745764 => h.2 s t hs hst fun e he => w745764 e (hE he)⟩

theorem w731238.w899790 : Function.Injective (w731238.w501155 ⊥ : w731238 I j → w199009 I j) :=
  fun _ _ h => Subtype.ext (funext fun i => v640090 (w731238.w403292.1 h i))

theorem w731238.w622120 {Y Y' : v973332 w656522} (h : Y ≤ Y') {ω ω' : w731238 I j}
    (e : ω.w501155 Y = ω'.w501155 Y) : ω.w501155 Y' = ω'.w501155 Y' :=
  w731238.w403292.2 fun i => h (w731238.w403292.1 e i)

theorem w731238.w287119 (h : I ⊆ J) {Y : v973332 w656522} (hY : Y.w662836 I) (ω ω' : w731238 J j) :
    ω.w501155 Y = ω'.w501155 Y ↔ (ω.v163401 h).w501155 Y = (ω'.v163401 h).w501155 Y := by
  have k : ∀ b : v176951 J, Y (v973109 J b) (v973109 I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (w359708.w947243.2 fun n hn => by simp [v973109, hn, h hn])
  simp only [w731238.w403292]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem w874901 : w856124 ⊤ I j = 0 := by
  have : #(univ.image (w731238.w501155 ⊤ : w731238 I j → w199009 I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact w731238.w403292.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [w856124, h]

theorem w850303 (I : Finset w656522) : ∃ C : ℝ, ∀ (Y : v973332 w656522) (j : ℕ), #I ≤ j →
    |w856124 Y I j - 2 ^ j * w536605 I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (v176951 I), fun Y j h => ?_⟩
  have key := w631040.w999975 (by positivity) (w287006 h) (v500975 Y)
  have e2 : ∀ a : v176951 I, ({b | v500975 Y b = v500975 Y a} : Finset _) = v500975 Y a := fun a => by
    ext b; rw [mem_filter, w001036]; simp [v500975, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (w731238.w501155 Y : w731238 I j → w199009 I j) =
      (w631040.w395860 _ _ (2 ^ j)).image (v500975 Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, w631040.w390309]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have w694113 : w536605 I Y = univ.expect fun a => -Real.log ((v500975 Y a).dens : ℝ) := rfl
  rw [w856124, e1, w694113]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem w117853 {x : w142571 w656522} (hx : x.v818032) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : w947874 x (univ.image fun α : Fin n => e α.succ)) (I : Finset w656522) (j : ℕ) :
    w514920 x I j =
      v489123 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * w856124 (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold w514920
  rw [← h0, (w631040.w190609 e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, w846707⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (w846707.ge.trans (hI.mono (le_max_right _ _))), w874901]

theorem w911203 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → v973332 w656522) (hY : Monotone Y)
    (h0 : Y 0 ≤ w253013 I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : w731238 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = w856124 (Y i.castSucc) I j - w856124 (Y i.succ) I j) ∧
      ∀ m ω ω', ω.w501155 (Y m) = ω'.w501155 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := w731238.v221347 hj
  obtain ⟨n, e, hn, he⟩ := w631040.w911203 (X := w731238 I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => w731238.w501155 (Y m))
    (fun m g ω ω' => by
      show (g • ω).w501155 (Y m) = (g • ω').w501155 (Y m) ↔ ω.w501155 (Y m) = ω'.w501155 (Y m)
      rw [w731238.w403292, w731238.w403292]
      exact ⟨fun h i => by simpa [w731238.w444404] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => w731238.w622120 (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [v382659] using w359708.w947243.1 (h0 (w731238.w403292.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact w731238.w403292.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (w731238.w501155 (Y m) : w731238 I j → w199009 I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [w856124, w856124, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem w145184 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (v176951 I), ∀ a, v973109 I (τ a) = g (v973109 I a) := by
  have key : ∀ a : v176951 I, v973109 I (fun n : I => g (v973109 I a) n) = g (v973109 I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [v973109, hn]
      · simp [v973109, hn, w359708.w741378.1 (hg.1 (v973109 I a)) n hn]
  have inj : Function.Injective fun a : v176951 I => fun n : I => g (v973109 I a) n :=
    fun a b h => v640090 (g.injective (by
      rw [← key a, ← key b]; exact congrArg (v973109 I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem w017704 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : w731238 I j ≃ w731238 I j, ∀ (Y : v973332 w656522) ω ω',
      (e ω).w501155 (Y.move g) = (e ω').w501155 (Y.move g) ↔ ω.w501155 Y = ω'.w501155 Y := by
  obtain ⟨τ, hτ⟩ := w145184 hg
  let f (τ : Equiv.Perm (v176951 I)) (ω : w731238 I j) : w731238 I j :=
    ⟨fun i => τ (ω.1 i), w631040.w089917.w892979 ω.2 τ⟩
  let e : w731238 I j ≃ w731238 I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [w731238.w403292, he, hτ, w359708.w863001, Equiv.symm_apply_apply]⟩

theorem w880906 {g : Equiv.Perm (v257026 w656522)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  w359708.w880906 hg h

end w357961.v174784
