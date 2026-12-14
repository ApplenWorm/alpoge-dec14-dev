module

public import P.M38826
public import P.M52545
public import P.M82434
public import P.M80661
public import P.M20407
public import P.M48199
public import P.M16394

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961 w903466 w357961.w080701

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w375732 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type} (s : Finset ι) :
    w381257 s (fun _ : ι => (0 : X)) = 0 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, ih]
    simp

private theorem w455489 {q : σ → ℕ} [∀ α, NeZero (q α)] {X : ∀ α, w131897 → ZMod (q α)}
    (hU : w369767 fun ω α => X α ω) : w380137 X := by
  refine ⟨fun α => (w644756 hU α).1, fun c => ?_⟩
  have h1 : v780494 (fun ω => ∀ α, X α ω = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hU.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, v780494 (fun ω => X α ω = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(w644756 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

private theorem w840347 (A : v746865) : w848504 {x : A.M.F | x.v463997 = 0} where
  zero := w560912.w745794
  smul c x hx := by
    show (c • x).v463997 = 0
    rw [w560912.w064075, show x.v463997 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).v463997 = 0
    rw [w560912.w115079, show x.v463997 = 0 from hx, show y.v463997 = 0 from hy, add_zero]

omit [DecidableEq σ] in
private theorem w597422 (A : v746865) {Γ : σ → Type} (Z : ∀ α, w131897 → Γ α) (hL : ∀ α, Loc (Z α))
    (t : σ → ℝ≥0) : (w392675 A.tow058570 Z t).v463997 = 0 :=
  (w840347 A).w381257 fun j _ => (w840347 A).smul _ _ (A.tow058570.w292090 (w437213 (hL j))).1

omit [Fintype σ] [DecidableEq σ] in
private theorem w094338 {Γ : σ → Type} {E : w131897 → ∀ α, Γ α} (h : Loc E) (α : σ) : Loc fun ω => E ω α := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun ω ω' h' => congrFun (hI h') α⟩

theorem w154686 {A : v746865} {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (w512847 : w380137 Z) {x y : σ → A.M.F}
    (hx : ∀ α, (x α).v463997 = 0 ∧ v050344 (Z α) (x α)) (hy : ∀ α, (y α).v463997 = 0 ∧ v050344 (Z α) (y α)) :
    w381257 Finset.univ x ⊞₂ w381257 Finset.univ y = w381257 Finset.univ (fun α => x α ⊞₂ y α) ∧
      w225675 (w381257 Finset.univ x) ^ 2 = ∑ α, w225675 (x α) ^ 2 ∧
      w530770 (w381257 Finset.univ x) (w381257 Finset.univ y) = ∑ α, w530770 (x α) (y α) := by
  have hx' : ∀ α, v050344 (Z α) (x α) ∧ (x α).v463997 = 0 := fun α => ⟨(hx α).2, (hx α).1⟩
  have hy' : ∀ α, v050344 (Z α) (y α) ∧ (y α).v463997 = 0 := fun α => ⟨(hy α).2, (hy α).1⟩
  have h0 : ∀ α, v050344 (Z α) ((fun _ => (0 : A.M.F)) α) ∧ ((fun _ => (0 : A.M.F)) α).v463997 = 0 :=
    fun α => ⟨(w140289 (Z α)).1.zero, w560912.w745794⟩
  obtain ⟨-, hip, w046396⟩ := w128442 A w512847 hx' hy'
  obtain ⟨hd, -, -⟩ := w128442 A w512847 hx' h0
  refine ⟨w046396, ?_, hip⟩
  rw [w375732] at hd
  simpa [w225675] using hd

theorem w384228 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {A : ∀ α, w131897 → Γ α}
    {B : ∀ α, w131897 → Δ α} (hA : w369767 fun ω α => A α ω) (hB : ∀ α, w704569 (B α) (A α)) (w955620 : ∀ α, w369767 (B α)) :
    w369767 fun ω α => B α ω := by
  obtain ⟨g, I, hd, w578199⟩ := w380137.w731748 (w834876.mp hA).2
  have w600512 : ∀ α, DependsOn (w205776 g (B α)) (I α : Set v642603) := fun α =>
    w063112.w366782 (w578199 α) fun ω ω' h => hB α _ _ h
  have hI : w380137 fun α => w205776 g (B α) := w063112.w902886 w600512 hd
  have hU : w369767 fun ω α => w205776 g (B α) ω := w834876.mpr ⟨fun α => (w955620 α).w205776 g, hI⟩
  have hU' := hU.w205776 g⁻¹
  convert hU' using 1
  funext ω α
  simp [w205776, Equiv.Perm.inv_def]

variable (w : w178017) {sc : w816080} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}

def w178017.w664843 (J : ∀ α, w.w514595 sc (q α) (a α)) (s : σ → ℝ≥0) (X : ∀ α, w131897 → ZMod (q α)) : w.A.M.F :=
  w381257 Finset.univ fun α => s α • (J α).Y (X α)

theorem w178017.w280064 (J : ∀ α, w.w514595 sc (q α) (a α)) (s : σ → ℝ≥0) :
    Eqv (fun E : w131897 → (∀ α, ZMod (q α)) => w.w664843 J s fun α ω => E ω α) := by
  intro g E hE
  unfold w178017.w664843
  rw [w093033]
  congr 1
  funext α
  rw [smul_comm g (s α), (J α).eqv g (fun ω => E ω α) (w644756 (X := fun α ω => E ω α) hE α)]
  rfl

theorem w178017.w924028 (J : ∀ α, w.w514595 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, w131897 → ZMod (q α)}
    (hU : w369767 fun ω α => X α ω) : (w.w664843 J s X).v463997 = 0 := by
  exact w.w586851 Finset.univ s (fun α => (J α).Y (X α)) fun α _ => (J α).mean (X α) (w644756 hU α)

theorem w178017.w571911 (J : ∀ α, w.w514595 sc (q α) (a α)) (s : σ → ℝ≥0) {X : ∀ α, w131897 → ZMod (q α)}
    (hU : w369767 fun ω α => X α ω) : v050344 (fun ω α => X α ω) (w.w664843 J s X) := by
  exact (w140289 _).1.w381257 fun α _ => (w140289 _).1.smul _ _
    (((J α).fix (X α) (w644756 hU α)).mono fun ω ω' h => congrFun h α)

theorem w178017.w456928 (J : ∀ α, w.w514595 sc (q α) (a α)) {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀)
    {X : ∀ α, w131897 → ZMod (q α)} (hU : w369767 fun ω α => X α ω) :
    w225675 (w.w664843 J s X) ^ 2 ≤ (s₀ : ℝ) ^ 2 * ∑ α, (w081091 sc.n (a α) (a α) + 100 * sc.e * sc.T) := by
  have hI : w380137 X := w455489 hU
  have hc : ∀ α, (s α • (J α).Y (X α)).v463997 = 0 ∧ v050344 (X α) (s α • (J α).Y (X α)) := fun α =>
    ⟨by rw [w560912.w064075, (J α).mean (X α) (w644756 hU α), mul_zero],
      (w140289 _).1.smul _ _ ((J α).fix (X α) (w644756 hU α))⟩
  obtain ⟨-, hn, -⟩ := w154686 hI hc hc
  unfold w178017.w664843
  rw [hn, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hb := abs_le.mp (w178017.w514595.w099495 w (J α) (w644756 hU α))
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

theorem w214300 {A : v746865} (s : σ → ℝ≥0) :
    w762319 (fun E : w131897 → (∀ α, ZMod (q α)) => w392675 A.tow058570 (fun α ω => E ω α) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (w094338 hE.1 α)]
    rfl
  · exact w755866 A.prod (w597422 A _ (fun α => w094338 hE.1 α) s)

private theorem w464717 {A : v746865} {ι : Type} [DecidableEq ι] (I : ι → Finset v642603)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (s : ι → ℝ≥0) (y : ι → w142571 v642603)
    (hy : ∀ a, (y a).w892331 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : w142571 v642603, x.w892331 (l.toFinset.biUnion I) ∧
      A.F x = (l.map fun a => s a • A.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨w142571.v665726, w142571.w413883, A.tow058570.w646749⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun h => ha (h ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : w142571 v642603, xa.w892331 (I a) ∧ A.F xa = s a • A.F (y a) := by
      by_cases h0 : s a = 0
      · exact ⟨w142571.v665726, w142571.w413883, by rw [h0, w903466.v720974]; exact A.tow058570.w646749⟩
      · exact ⟨(y a).v563462 (s a), (hy a).v563462 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          A.tow058570.scale (s a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [A.tow058570.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem w981644 {A : v746865} (s : σ → ℝ≥0) {E : w131897 → (∀ α, ZMod (q α))} (hE : w369767 E) :
    w950391 A (w392675 A.tow058570 (fun α ω => E ω α) s) := by
  classical
  have hI : w380137 fun α ω => E ω α := w455489 (X := fun α ω => E ω α) hE
  obtain ⟨g, I, hd, w578199⟩ := w380137.w731748 hI
  have hL : ∀ α, Loc fun ω => E ω α := fun α => w094338 hE.1 α
  have hy : ∀ α, (w142571.F (Setoid.ker (w205776 g fun ω => E ω α))).w892331 (I α) :=
    fun α => w142571.w861120 (w736670.mp (w578199 α))
  obtain ⟨x, hx, hF⟩ := w464717 (A := A) I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • w392675 A.tow058570 (fun α ω => E ω α) s =
      w381257 Finset.univ fun α => s α • A.F (w142571.F (Setoid.ker (w205776 g fun ω => E ω α))) := by
    unfold w392675
    rw [w093033]
    congr 1
    funext α
    rw [smul_comm g (s α), w700113 g (hL α)]
    rfl
  have hP : x.v818032 := ⟨_, hx⟩
  have hx' : A.F x = g • w392675 A.tow058570 (fun α ω => E ω α) s := by
    rw [hg, hF]
    rfl
  have hr : w663204 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← A.tow058570.w692932 (g⁻¹) hP, ← A.tow058570.v050755, hx', inv_smul_smul]

private theorem w491891 {A : v746865} {Γ Δ : Type} {X : w131897 → Γ} {Y : w131897 → Δ} (h : Indep X Y)
    (t r : ℝ≥0) :
    t • w851296 A.tow058570 X ⊞₂ (t + r) • w851296 A.tow058570 Y =
      t • w851296 A.tow058570 (v908891 X Y) ⊞₂ r • w851296 A.tow058570 Y := by
  have hX : Loc X := h.1
  have hY : Loc Y := h.2.1
  have hN : w521195 (t • w851296 A.tow058570 X) :=
    w755866 A.prod ((w840347 A).smul _ _ (A.tow058570.w292090 (w437213 hX)).1)
  rw [← w224828, (w408906 h hN ((w140289 X).1.smul _ _ (w866599 hX))
    ((w140289 Y).1.smul _ _ (w866599 hY)) ((w140289 Y).1.smul _ _ (w866599 hY))).2, ← w658576,
    ← (w878789 h).1]

private theorem w161304 {A : v746865} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s α ≤ s₀) {V E' : w131897 → (∀ α, ZMod (q α))} (hV : w369767 (v908891 V E')) :
    w392675 A.tow058570 (fun α ω => V ω α) s ⊞₂ s₀ • w851296 A.tow058570 E' =
      w381257 Finset.univ fun α => s α • w851296 A.tow058570 (v908891 (fun ω => V ω α) fun ω => E' ω α) ⊞₂
        (s₀ - s α) • w851296 A.tow058570 (fun ω => E' ω α) := by
  have w745764 : w369767 E' := w369767.snd hV
  have w720541 : ∀ α, Loc fun ω => E' ω α := fun α => w094338 w745764.1 α
  have w833823 : ∀ α, Loc fun ω => V ω α := fun α => w094338 (w369767.v206528 hV).1 α
  have w526724 : w380137 fun α ω => E' ω α := ((w834876 (E := fun α ω => E' ω α)).mp w745764).2
  have h1 : w392675 A.tow058570 (fun α ω => E' ω α) 1 = w851296 A.tow058570 E' := w231015 A.tow058570 w526724 w720541
  have hF : s₀ • w851296 A.tow058570 E' =
      w381257 Finset.univ fun α => s₀ • w851296 A.tow058570 (fun ω => E' ω α) := by
    rw [← h1]
    unfold w392675
    rw [w024786]
    simp only [Pi.one_apply, one_smul]
  let e : (∀ α, ZMod (q α)) × (∀ α, ZMod (q α)) ≃ ∀ α, ZMod (q α) × ZMod (q α) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : w369767 fun ω α => (V ω α, E' ω α) := w063112.w523873 hV e
  have hIP : w380137 fun α ω => (V ω α, E' ω α) :=
    ((w834876 (E := fun α ω => (V ω α, E' ω α))).mp hP).2
  have hx : ∀ α, v050344 (fun ω => (V ω α, E' ω α)) (s α • w851296 A.tow058570 (fun ω => V ω α)) ∧
      (s α • w851296 A.tow058570 (fun ω => V ω α)).v463997 = 0 := fun α =>
    ⟨(w140289 _).1.smul _ _ ((w866599 (w833823 α)).mono fun ω ω' h => congrArg Prod.fst h),
      (w840347 A).smul _ _ (A.tow058570.w292090 (w437213 (w833823 α))).1⟩
  have hx' : ∀ α, v050344 (fun ω => (V ω α, E' ω α)) (s₀ • w851296 A.tow058570 (fun ω => E' ω α)) ∧
      (s₀ • w851296 A.tow058570 (fun ω => E' ω α)).v463997 = 0 := fun α =>
    ⟨(w140289 _).1.smul _ _ ((w866599 (w720541 α)).mono fun ω ω' h => congrArg Prod.snd h),
      (w840347 A).smul _ _ (A.tow058570.w292090 (w437213 (w720541 α))).1⟩
  obtain ⟨-, -, hb⟩ := w128442 A hIP hx hx'
  rw [hF]
  refine hb.trans (congrArg (w381257 Finset.univ) (funext fun α => ?_))
  have hi : Indep (fun ω => V ω α) (fun ω => E' ω α) :=
    (w369767.v255836 hV).mono (fun ω ω' h => congrFun h α) (fun ω ω' h => congrFun h α)
  have := w491891 (A := A) hi (s α) (s₀ - s α)
  rwa [add_tsub_cancel_of_le (hs α)] at this

theorem w090835 {A : v746865} {s : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s α ≤ s₀) :
    Le (fun E : w131897 → (∀ α, ZMod (q α)) => w392675 A.tow058570 (fun α ω => E ω α) s)
      (fun E => s₀ • w851296 A.tow058570 E) := by
  intro E E' h
  have hD : w369767 (v908891 (fun ω => E ω + E' ω) E') := w369767.w153800 h id
  refine (w161304 hs hD).trans (Eq.trans ?_ (w161304 hs h).symm)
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

end w883580
