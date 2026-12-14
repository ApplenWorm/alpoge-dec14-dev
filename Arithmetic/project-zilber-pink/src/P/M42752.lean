module
public import P.M89921
public import P.M52545
public import P.M59638
public import P.M80661
public import P.M26657
public import P.M47719
public import P.M23301

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w375732 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι) :
    w381257 s (fun _ : ι => (0 : X)) = 0 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem w455489 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, w131897 → Γ α}
    (hU : w369767 fun ω α => X α ω) : w380137 X :=
  ((w834876 (E := X)).mp hU).2

private theorem w750216 {Γ : σ → Type} [∀ α, Fintype (Γ α)] {X : ∀ α, w131897 → Γ α}
    (hX : w369767 fun o α => X α o) (α : σ) : w369767 (X α) := by
  exact (w834876.mp hX).1 α

private theorem w019281 (h : v166225 L) : w521195 (0 : h.W.M.F) := by
  have h0 : w521195 (w851296 h.W (fun _ : w131897 => ())) := w386961 ⟨∅, fun _ _ _ => rfl⟩
  have := (h.toExt.w038301).2.2 0 _ h0
  rwa [w903466.v720974] at this

private theorem w056461 (h : v166225 L) : w848504 {x : h.W.M.F | w521195 x} where
  zero := w019281 h
  smul c x hx := (h.toExt.w038301).2.2 c x hx
  box x hx y hy := (h.toExt.w038301).2.1 x y hx hy

omit [DecidableEq σ] in
private theorem w970876 (h : v166225 L) {Γ : σ → Type} (Z : ∀ α, w131897 → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : w521195 (w392675 h.W Z t) :=
  (w056461 h).w381257 fun j _ => (w056461 h).smul _ _ (w386961 (hL j))

omit [Fintype σ] [DecidableEq σ] in
private theorem w094338 {Γ : σ → Type} {E : w131897 → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem w154686 {h : v166225 L} {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (w512847 : w380137 Z) {x y : σ → h.W.M.F}
    (hx : ∀ α, w521195 (x α) ∧ v050344 (Z α) (x α)) (hy : ∀ α, w521195 (y α) ∧ v050344 (Z α) (y α)) :
    w381257 Finset.univ x ⊞₂ w381257 Finset.univ y = w381257 Finset.univ (fun α => x α ⊞₂ y α) ∧
      w225675 (w381257 Finset.univ x) ^ 2 = ∑ α, w225675 (x α) ^ 2 ∧
      w530770 (w381257 Finset.univ x) (w381257 Finset.univ y) = ∑ α, w530770 (x α) (y α) := by
  have hx' : ∀ α, v050344 (Z α) (x α) ∧ w521195 (x α) := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, v050344 (Z α) (y α) ∧ w521195 (y α) := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, v050344 (Z α) ((fun _ => (0 : h.W.M.F)) α) ∧ w521195 ((fun _ => (0 : h.W.M.F)) α) :=
    fun α => ⟨(w140289 (Z α)).1.zero, w019281 h⟩
  obtain ⟨-, hip, w046396⟩ := w128442 h w512847 hx' hy'
  obtain ⟨hd, -, -⟩ := w128442 h w512847 hx' h0
  refine ⟨w046396, ?_, hip⟩
  rw [w375732] at hd
  simpa [w225675] using hd

variable (w : w178017 L) {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def w178017.w664843 (J : ∀ α, w.w514595 sc β (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, w131897 → w778835 w.D (q α)) : w.W.M.F :=
  w381257 Finset.univ fun α => s α • (J α).Y (X α)

theorem w178017.w280064 (J : ∀ α, w.w514595 sc β (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : w131897 → (∀ α, w778835 w.D (q α)) => w.w664843 J s fun α ω => E ω α) := by
  intro g E hE
  unfold w178017.w664843
  rw [w093033]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (w750216 (X := fun α ω => E ω α) hE α)]
  rfl

theorem w178017.w924028 (J : ∀ α, w.w514595 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, w131897 → w778835 w.D (q α)}
    (hU : w369767 fun ω α => X α ω) : w521195 (w.w664843 J s X) :=
  (w056461 w.tov166225).w381257 fun α _ => (w056461 w.tov166225).smul _ _
    ((J α).w252960 (X α) (w750216 hU α))

theorem w178017.w571911 (J : ∀ α, w.w514595 sc β (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, w131897 → w778835 w.D (q α)}
    (hU : w369767 fun ω α => X α ω) : v050344 (fun ω α => X α ω) (w.w664843 J s X) := by
  exact (w140289 _).1.w381257 fun α _ => (w140289 _).1.smul _ _
    (((J α).fix (X α) (w750216 hU α)).mono fun ω ω' h => congrFun h α)

theorem w178017.w456928 (J : ∀ α, w.w514595 sc β (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, w131897 → w778835 w.D (q α)} (hU : w369767 fun ω α => X α ω) :
    w225675 (w.w664843 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (w081091 sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : w380137 X := w455489 hU
  have hc : ∀ α, w521195 (s α • (J α).Y (X α)) ∧ v050344 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨(w056461 w.tov166225).smul _ _ ((J α).w252960 (X α) (w750216 hU α)),
      (w140289 _).1.smul _ _ ((J α).fix (X α) (w750216 hU α))⟩
  obtain ⟨-, hn, -⟩ := w154686 (h := w.tov166225) hI hc hc
  unfold w178017.w664843
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (w178017.w514595.w099495 w (J α) (w750216 hU α))
  have hs' : (s α : ℝ) ≤ s₀ := by exact_mod_cast hs α
  have hs0 : (0 : ℝ) ≤ s α := (s α).2
  have w143865 : 0 ≤ w225675 ((J α).Y (X α)) ^ 2 := sq_nonneg _
  rw [w889675, mul_pow]
  have hsq : (s α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs' 2
  have hle : w225675 ((J α).Y (X α)) ^ 2 ≤ w081091 sc.n (a α) (a α) + 100 * sc.e * sc.T := by linarith [hb.2]
  calc (s α : ℝ) ^ 2 * w225675 ((J α).Y (X α)) ^ 2 ≤ (s₀ : ℝ) ^ 2 * w225675 ((J α).Y (X α)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq w143865
    _ ≤ (s₀ : ℝ) ^ 2 * (w081091 sc.n (a α) (a α) + 100 * sc.e * sc.T) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)

variable {G : σ → Type} [∀ α, AddCommGroup (G α)] [∀ α, Fintype (G α)]

theorem w214300 {h : v166225 L} (s : σ → ℝ≥0) :
    w762319 (fun E : w131897 → (∀ α, G α) => w392675 h.W (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (w094338 hE.1 α)]
    rfl
  · exact w970876 h _ (fun α => w094338 hE.1 α) s

private theorem w464717 {h : v166225 L} {ι : Type} [DecidableEq ι] (I : ι → Finset v642603)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → w142571 v642603)
    (hy : ∀ a, (y a).w892331 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : w142571 v642603, x.w892331 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => s a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨w142571.v665726, w142571.w413883, h.W.w646749⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : w142571 v642603, xa.w892331 (I a) ∧ h.W.F xa = s a • h.W.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨w142571.v665726, w142571.w413883, by rw [h0, w903466.v720974]; exact h.W.w646749⟩
      · exact ⟨(y a).v563462 (s a), (hy a).v563462 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem w981644 {h : v166225 L} (s : σ → ℝ≥0) {E : w131897 → (∀ α, G α)} (hE : w369767 E) :
    w950391 h (w392675 h.W (fun α ω => E ω α) s) := by
  classical
  have hI : w380137 fun α ω => E ω α := w455489 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, w578199⟩ := w380137.w731748 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => w094338 hE.1 α
  have hy : ∀ α, (w142571.F (Setoid.ker (w205776 g fun ω => E ω α))).w892331 (I α) :=
    fun α => w142571.w861120 (w736670.mp (w578199 α))
  obtain ⟨x, hx, hF⟩ := w464717 (h := h) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • w392675 h.W (fun α ω => E ω α) s =
      w381257 Finset.univ fun α => s α • h.W.F (w142571.F (Setoid.ker (w205776 g fun ω => E ω α))) := by
    unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (hL α)]
    rfl
  have hP : x.v818032 := ⟨_, hx⟩
  have hx' : h.W.F x = g • w392675 h.W (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : w663204 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.w692932 (g⁻¹) hP, ← h.W.v050755, hx', inv_smul_smul]

private theorem w491891 {h : v166225 L} {Γ Δ : Type} {X : w131897 → Γ} {Y : w131897 → Δ} (hi : Indep X Y)
    (t r : ℝ≥0) :
    t • w851296 h.W X ⊞₂ (t + r) • w851296 h.W Y = t • w851296 h.W (v908891 X Y) ⊞₂ r • w851296 h.W Y := by
  haveI : h.W.IsDense := h.toExt.w175832
  have hX : Loc X := hi.1
  have hY : Loc Y := hi.2.1
  have hN : w521195 (t • w851296 h.W X) := (w056461 h).smul _ _ (w386961 hX)
  rw [← w224828, (w408906 hi hN ((w140289 X).1.smul _ _ (w866599 hX))
    ((w140289 Y).1.smul _ _ (w866599 hY)) ((w140289 Y).1.smul _ _ (w866599 hY))).2, ← w658576,
    ← (w878789 hi).1]

private theorem w161304 {h : v166225 L} {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : w131897 → (∀ α, G α)} (hV : w369767 (v908891 V E')) :
    w392675 h.W (fun α ω => V ω α) s ⊞₂ s₀ • w851296 h.W E' =
      w381257 Finset.univ fun α => s α • w851296 h.W (v908891 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • w851296 h.W (fun ω => E' ω α) := by
  haveI : h.W.IsDense := h.toExt.w175832
  have w745764 : w369767 E' := w369767.snd hV
  have w720541 : ∀ α, Loc fun ω => E' ω α := fun α => w094338 w745764.1 α
  have w833823 : ∀ α, Loc fun ω => V ω α := fun α => w094338 (w369767.v206528 hV).1 α
  have w526724 : w380137 fun α ω => E' ω α := ((w834876 (E := fun α ω => E' ω α)).mp w745764).2
  have h1 : w392675 h.W (fun α ω => E' ω α) 1 = w851296 h.W E' := w231015 h.W w526724 w720541
  have hF : s₀ • w851296 h.W E' = w381257 Finset.univ fun α => s₀ • w851296 h.W (fun ω => E' ω α) := by
    rw [← h1]
    unfold w392675
    rw [w024786]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, G α) × (∀ α, G α) ≃ ∀ α, G α × G α :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : w369767 fun ω α => (V ω α, E' ω α) := w063112.w523873 hV e
  have hIP : w380137 fun α ω => (V ω α, E' ω α) :=
    ((w834876 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, v050344 (fun ω => (V ω α, E' ω α)) (s α • w851296 h.W (fun ω => V ω α)) ∧
      w521195 (s α • w851296 h.W (fun ω => V ω α)) := fun α =>
    ⟨(w140289 _).1.smul _ _ ((w866599 (w833823 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (w056461 h).smul _ _ (w386961 (w833823 α))⟩
  have hx' : ∀ α, v050344 (fun ω => (V ω α, E' ω α)) (s₀ • w851296 h.W (fun ω => E' ω α)) ∧
      w521195 (s₀ • w851296 h.W (fun ω => E' ω α)) := fun α =>
    ⟨(w140289 _).1.smul _ _ ((w866599 (w720541 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (w056461 h).smul _ _ (w386961 (w720541 α))⟩
  obtain ⟨-, -, hb⟩ := w128442 h hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (w381257 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (w369767.v255836 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := w491891 (h := h) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem w090835 {h : v166225 L} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : w131897 → (∀ α, G α) => w392675 h.W (fun α ω => E ω α) s) (fun E => s₀ • w851296 h.W E) := by
  intro E E' hE
  have hD : w369767 (v908891 (fun ω => E ω + E' ω) E') := w369767.w153800 hE id
  refine (w161304 hs hD).trans (Eq.trans ?_ (w161304 hs hE).symm)
  refine congrArg (w381257 Finset.univ) (funext fun α => ?_)
  have f1 : w704569 (v908891 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) (v908891 (fun ω => E ω α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    exact ⟨by rw [h'.1, h'.2], h'.2⟩
  have f2 : w704569 (v908891 (fun ω => E ω α) fun ω => E' ω α) (v908891 (fun ω => (E ω + E' ω) α) fun ω => E' ω α) := by
    intro ω ω' h'
    simp only [Prod.mk.injEq, Pi.add_apply] at h' ⊢
    refine ⟨?_, h'.2⟩
    have h3 := h'.1
    rw [h'.2] at h3
    exact add_right_cancel h3
  rw [w715882 f1 f2]

end w883580.Field.v690086
