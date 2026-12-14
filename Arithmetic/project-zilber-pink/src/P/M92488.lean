module
public import P.M52273
public import P.M59638
public import P.M90161
public import P.M28661
public import P.M27058
public import P.M69642
public import P.M47972
public import P.M68071
public import P.M52545
public import P.M53282
public import P.M42671
public import P.M62551
public import P.M67268
public import P.M12605
public import P.M17797
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w456370
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, w131897 → Γ k) (s : κ → ℝ≥0)

theorem w878203 : w848504 {y : h.W.M.F | y.v463997 = 0} where
  zero := w560912.w745794
  smul c x hx := by
    show (c • x).v463997 = 0
    rw [w560912.w064075, show x.v463997 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).v463997 = 0
    rw [w560912.w115079, show x.v463997 = 0 from hx, show y.v463997 = 0 from hy, add_zero]

theorem w573395 {y : h.W.M.F} (hy : y.v463997 = 0) : y.w219048 = y := by
  unfold w560912.w219048
  rw [hy, neg_zero, w560912.w352774]

theorem w768963 (hL : ∀ k, Loc (Z k)) : (w392675 h.W Z s).v463997 = 0 :=
  (w878203 h).w381257 fun k _ => (w878203 h).smul _ _ (h.W.w292090 (w437213 (hL k))).1

theorem w733525 (w512847 : w380137 Z) {Θ : κ → Type} {A : ∀ k, w131897 → Θ k} (w569935 : ∀ k, Loc (A k))
    (w142865 : ∀ k, w704569 (A k) (Z k)) :
    w851296 h.W (fun o k => A k o) = w381257 Finset.univ fun k => w851296 h.W (A k) := by
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  apply MulAction.injective g
  beta_reduce
  rw [w093033, w700113 g (w291336 w569935)]
  have h1 : (fun k => g • w851296 h.W (A k)) = fun k => w851296 h.W (w205776 g (A k)) :=
    funext fun k => w700113 g (w569935 k)
  rw [h1]
  exact w729136 h.W (Z := fun k => w205776 g (A k))
    (fun k => fun _ _ hxy => w142865 k _ _ (w578199 k hxy)) hd

theorem w751509 (w512847 : w380137 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, w131897 → Θ k} (hA : ∀ k, w369767 (A k)) (w142865 : ∀ k, w704569 (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ w530770 (w851296 h.W (fun o k => A k o)) (w392675 h.W Z s) := by
  have w569935 : ∀ k, Loc (A k) := fun k => (hL k).w966344 (w142865 k)
  rw [w733525 h Z w512847 w569935 w142865, show w392675 h.W Z s = w381257 Finset.univ (fun k => s k • w851296 h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.w175832
  have key := (w890687 (W := h.W) w512847 (w357961.w080701.v724198.w873154 (w291336 hL))
    (𝒦 := fun k => {y : h.W.M.F | w521195 y ∧ w080701.v050344 (Z k) y}) (fun k => w732977 (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => w851296 h.W (A k)) (x' := fun k => s k • w851296 h.W (Z k))
    (fun k => ⟨w386961 (w569935 k), (w866599 (w569935 k)).mono (w142865 k)⟩)
    (fun k => w565900 (h := h) (hL k) (fun _ _ e => e) (s k))
    ((w140289 _).1.zero) ((w140289 _).1.zero)).2.2.1
  simp only [w360789, w468558, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [w659468, w044525, w040912 (hL k) (w142865 k), (hA k).H]

theorem w739750 (w512847 : w380137 Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, w131897 → Θ k} (hA : ∀ k, w369767 (A k)) (w142865 : ∀ k, w704569 (A k) (Z k)) (p : v921748 L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.v485645 p).b (w851296 h.W (fun o k => A k o)) ((h.v485645 p).v885041 (w392675 h.W Z s)) := by
  have w569935 : ∀ k, Loc (A k) := fun k => (hL k).w966344 (w142865 k)
  have h1 := w982185.w099375 h p (w851296 h.W (fun o k => A k o)) (w392675 h.W Z s)
  have hm : (w851296 h.W (fun o k => A k o)).v463997 = 0 := (h.W.w292090 (w437213 (w291336 w569935))).1
  rw [w573395 h hm, w573395 h (w768963 h Z s hL)] at h1
  exact (w751509 h Z s w512847 hL hA w142865).trans h1

theorem w970876 (w512847 : w380137 Z) (hL : ∀ k, Loc (Z k)) : w521195 (w392675 h.W Z s) :=
  ((w732977 (h := h) (fun o k => Z k o)).w381257 fun k _ =>
    w565900 (h := h) (w291336 hL) (fun _ _ e => congrFun e k) (s k)).1

theorem w703193 (hL : ∀ k, Loc (Z k)) : v050344 (fun o k => Z k o) (w392675 h.W Z s) :=
  (w140289 _).1.w381257 fun k _ => (w140289 _).1.smul _ _ ((w866599 (hL k)).mono fun _ _ e => congrFun e k)

theorem w464717 {ι : Type} [DecidableEq ι] (I : ι → Finset v642603)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → w142571 v642603)
    (hy : ∀ a, (y a).w892331 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : w142571 v642603, x.w892331 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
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
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : w142571 v642603, xa.w892331 (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨w142571.v665726, w142571.w413883, by rw [h0, w903466.v720974]; exact h.W.w646749⟩
      · exact ⟨(y a).v563462 (t a), (hy a).v563462 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem w981644 (w512847 : w380137 Z) (hL : ∀ k, Loc (Z k)) : w950391 h (w392675 h.W Z s) := by
  classical
  obtain ⟨g, I, hd, w578199⟩ := w512847.w731748
  have hy : ∀ k, (w142571.F (Setoid.ker (w205776 g (Z k)))).w892331 (I k) :=
    fun k => w142571.w861120 (w736670.mp (w578199 k))
  obtain ⟨x, hx, hF⟩ := w464717 h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • w392675 h.W Z s = w381257 Finset.univ fun k => s k • h.W.F (w142571.F (Setoid.ker (w205776 g (Z k)))) := by
    unfold w392675
    rw [w093033]
    congr 1
    funext k
    rw [smul_comm g (s k), w700113 g (hL k)]
    rfl
  have hP : x.v818032 := ⟨_, hx⟩
  have hx' : h.W.F x = g • w392675 h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : w663204 (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.w692932 (g⁻¹) hP, ← h.W.v050755, hx', inv_smul_smul]

theorem w921500 (w512847 : w380137 Z) (hL : ∀ k, Loc (Z k)) :
    w225675 (w392675 h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← w206583, w366109 h.W ⟨2, two_ne_zero, by norm_num⟩ w512847 hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end w883580.Field.v690086.w456370
