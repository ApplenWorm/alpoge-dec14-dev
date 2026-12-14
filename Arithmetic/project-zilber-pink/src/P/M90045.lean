import P.M46449
import P.M34871
import P.M46480
import P.M37336

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w933418.w959494
open Matrix w581521.LT w581521.LT.A w581521.Lie w581521.L Complex Submodule
open Module (finrank)
open Top (w559729 v930451)
variable {D : w063846} {E : w559729} (p : v930451 D E) {V : Submodule ℂ (w295602 D.n ℂ)} {t x y : w295602 D.n ℂ} {i j : Fin p.m} {σ : w509195}

theorem v054026 (d : i ≠ j) (a : x ∈ v015092 (p.U i)) (b : y ∈ v015092 (p.U j)) : B D.L x y = 0 := w267521 (V := ⊥) (fun u c w e => by
  rw [← w721392, w860166.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem v930255 (h : ∀ j, v015092 (p.U j) ≤ V) (x) : x ∈ V :=
  w121806.2 (fun _ m => iSup_le (a := w039537 V) (fun j _ c => h j (w783293.2 c)) (p.sum.1.ge m)) (Top.U.w205845 x)
theorem w320162 (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := w413617.1 (v930255 p (fun i u a => w413617.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [w001567 _ a b, w350410 (v054026 p d a (w329597 _ b))]) x)
theorem w094317 (j σ i) : S σ ((p.P j).e i) ∈ v015092 (p.U j) := (p.P j).gen.1.2 σ i
theorem w105234 (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := w128633 D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (v930255 p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (w707046 x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := v930255 p (fun j => by
  have k : ∀ u, w557745 (W (p.P j)) ≤ (w557745 (W (p.P j))).comap (B D.L u) := fun u => w548684 fun σ y c => by
    rw [mem_comap, w750149]; exact w694448 σ (w320162 p j _ y c)
  exact (A.gen (p.P j) (W := w557745 (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => w694448 σ (w706950 i)).trans
    (w548684 (h j))) x
def T : Submodule ℂ (w295602 D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem w468405 : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem w492059 : w397177 (T p) := fun ρ t h => (w468405 p).2 fun j σ i =>
  let ⟨a, e⟩ := (w468405 p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← w233855 ρ (S σ _), ← w474321, ← w768669, w589823 ρ.symm, e]⟩
theorem w897652 : v337716 D.y₀ ∈ T p := (w468405 p).2 fun _ σ i => ⟨_, (w375690 _ σ i).symm⟩
theorem w619065 (j k) : v579514 (p.P j) k ∈ T p := (w468405 p).2 fun i σ l => by
  have m : v579514 (p.P j) k ∈ W (p.P j) := w073974 (w706950 k) (w582439 k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.v921748 E σ (.refl ℂ)
    · exact (w459975 p.cm q).elim (fun h => ⟨_, ((h _ _ (w795240 _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (w795240 _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((w881442 _).w067924 (p.w698839 j).1 (fun z => q z.symm) m (w706950 l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (v054026 p d (w329597 _ m) (w094317 p i σ l)).symm⟩
variable {p}
theorem w104815 (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := w105234 p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((w468405 p).1 a j σ i) ((w468405 p).1 b j σ i)
  have := w707046 (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem w687366 (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (w468405 p).2 fun j σ i => by
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (w795240 _ i) ((w881442 _).e0 i)
    ⟨w320162 p j _ _ (w706950 i), fun k => by
      rw [w707046, (w795240 _ i).2, map_smul, w750149, h _ (w492059 p _ _ (w619065 p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [w750149, ← e, w768669]⟩
theorem w396437 (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, w847231 (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (w468405 p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (w391106.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (w881442 _).v785579 i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem w207064 {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ w825663 D.L ℂ *ᵥ y = 0 := by
  have := w519622 (L := D.L) t x y
  rw [← w532108, ← w532108, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def v113116 (x : w295602 D.n ℂ) : Fin 2 → w295602 D.n ℂ := ![x, S w391106 x]
def v321794 (x : w295602 D.n ℂ) (_ : Fin 1) : w295602 D.n ℂ := B D.L x (S w391106 x)
abbrev w468464 (x : w295602 D.n ℂ) := w557745 (Set.range (v113116 x))
abbrev w778853 (x : w295602 D.n ℂ) := w557745 (Set.range (v321794 x))
theorem v387176 {a b} (c : a ∈ span ℂ (Set.range (v113116 x))) (e : b ∈ span ℂ (Set.range (v113116 x))) : B D.L a b ∈ span ℂ (Set.range (v321794 x)) := by
  have t : B D.L x (S w391106 x) ∈ span ℂ (Set.range (v321794 x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show v113116 x 0 = x from rfl, show v113116 x 1 = S w391106 x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, w346350, v365672 (S w391106 x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem w100349 (s : w397177 V) (a : x ∈ V) (b : B D.L x (S w391106 x) ∈ V) : w468464 x ⊔ w778853 x ≤ V :=
  sup_le (fun _ => w338257 .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s w391106 _ a)⟩) fun _ => w338257 .id fun σ _ => s σ _ b
theorem w960933 : w397177 (w468464 x ⊔ w778853 x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (w748070 σ u b) (w748070 σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : w847231 (p.P j) v x)
include h
theorem w942977 : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ w847231 (p.P j) u (v113116 x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.w391106⟩
theorem w656176 (i) : v113116 x i ∈ W (p.P j) := (w942977 h i).choose_spec.2.1
theorem v225854 (i) : v321794 x i ∈ W (p.P j) := w073974 h.1 h.w391106.1
theorem v075571 (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (v113116 x i)) = c • S σ (v113116 x i) :=
  let ⟨_, e⟩ := w396437 (w492059 p σ.symm t a) j
  ⟨_, by rw [w750149, e _ _ (w942977 h i).choose_spec.2, w768669]⟩
theorem w122443 : w778853 x ≤ T p := fun _ => w338257 .id fun σ _ => w492059 p σ _ (w687366 fun t a => by
  obtain ⟨c, e⟩ := w396437 a j
  rw [v321794, w707046, e _ _ h, e _ _ h.w391106]; simp)
theorem w148793 (t) (a : t ∈ T p) : ∀ w ∈ w468464 x ⊔ w778853 x, B D.L t w ∈ w468464 x ⊔ w778853 x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, w104815 a (w122443 h e), add_zero]
  refine mem_sup_left (w338257 (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := v075571 h a σ i
  rw [e]
  exact smul_mem _ c (w694448 σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem w732350 : w468464 x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => v253188 D.mem (w492059 p w391106) (fun w b => w350410 (w104815 (w897652 p) b)) w a.2 fun t b => by
  obtain ⟨l, w702372⟩ := w808713 (p.P j) v0
  rw [← toBilin'_apply']
  refine w338257 ((toBilin' (w825663 D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := w942977 h i
  show toBilin' (w825663 D.L ℂ) (S σ (v113116 x i)) t = 0
  rw [toBilin'_apply']
  refine w207064 (t := S σ (v579514 (p.P j) l)) (by rw [← w474321, e.2, w768669]) ((w104815 (w492059 p σ _ (w619065 p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using w702372
variable (x0 : x ≠ 0)
include x0
theorem w332101 (σ) (a : A.v921748 E σ (.refl ℂ)) (i) : S σ (v113116 x i) ∈ span ℂ (Set.range (v113116 x)) := by
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  have w814908 : ∀ u y, u = v ∨ u = -v → w847231 (p.P j) u y → y ∈ span ℂ (Set.range (v113116 x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.w391106 (w699584 x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := w942977 h i
  exact (w459975 p.cm a).elim (fun e => w814908 _ _ b (e _ _ c)) fun e => w814908 _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem w091238 : ∀ t ∈ w468464 x ⊔ w778853 x, ∀ w ∈ w468464 x ⊔ w778853 x, B D.L t w ∈ w468464 x ⊔ w778853 x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (w148793 h t (w122443 h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, v365672 u w]
  refine add_mem (mem_sup_right (w338257 (B D.L u) (fun ρ k => w338257 ((B D.L).flip (S ρ (v113116 x k))) (fun σ i => ?_) c) c'))
    (neg_mem (w148793 h w (w122443 h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, w750149, w589823]
  by_cases c : A.v921748 E (σ.trans ρ.symm) (.refl ℂ)
  · exact w964433 ρ (v387176 (w332101 h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact w350410 ((congrArg (S ρ) ((w881442 _).w067924 (p.w698839 j).1 c (w656176 h i) (w656176 h k))).trans (map_zero _))
theorem w450000 : B D.L x (S w391106 x) ≠ 0 := fun z => by
  obtain ⟨l, w702372⟩ := w808713 (p.P j) v0
  refine x0 (v253188 D.mem (W := span ℂ (Set.range (v113116 x))) (fun w => w207908 (S w391106) (w332101 h v0 x0 w391106 fun _ _ => id))
    (fun w => w207908 (B D.L (v337716 D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (v113116 x i) = c • v113116 x i⟩ := v075571 h (w897652 p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine w207908 (toBilin' (w825663 D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact w207064 (h.2 l) (h.2 l) (add_self_eq_zero.not.2 w702372)
  · have := w519622 (L := D.L) x (v579514 (p.P j) l) (S w391106 x)
    rw [← w532108, ← w532108, v365672, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left w702372
theorem w877941 : finrank ℂ ↥(w468464 x ⊔ w778853 x) = 3 * finrank ℂ ↥((w468464 x ⊔ w778853 x) ⊓ T p) := by
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  obtain ⟨d, w293545⟩ := R.dim D.mem (p.w698839 j).1 p.cm
  obtain ⟨l, w702372⟩ := w808713 (p.P j) v0
  have d2 := w293545 2 (v113116 x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (v579514 (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.w391106.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using w702372)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (w699584 (σ := w391106) x0)⟩) (w656176 h) (w332101 h v0 x0)
  have d1 := w293545 1 (v321794 x) (linearIndependent_unique_iff.2 (w450000 h v0 x0)) (v225854 h) fun σ a _ => by
    rw [v321794, w474321]; exact v387176 (w332101 h v0 x0 σ a 0) (w332101 h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (w468464 x) (w778853 x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (w122443 h)).trans (w732350 h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (w122443 h), w732350 h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem w539048 {q} (R : w288919 (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ w468464 x ⊔ w778853 x) : B D.L (S σ.symm (v337716 D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.v921748 E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (v337716 D.y₀)) (S ρ (g i)) = 0) → y ∈ w557745 (Set.range g) → B D.L (S σ.symm (v337716 D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    w338257 (B D.L (S σ.symm (v337716 D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.v921748 E ρ (.refl ℂ)
      · rw [R.id _ ((w881442 _).w670427 p.cm e (a i)), b ρ e]
      · rw [R.v187697 D.mem (p.w698839 j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (v225854 h) (fun ρ _ i => w104815 (w492059 p _ _ (w897652 p)) (w122443 h (w694448 ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (w656176 h) (fun ρ e i => w207908 (B D.L _) (N := ⊥) (fun i => ?_) (w332101 h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := w942977 h i
  rw [mem_bot, ← w225435 σ (v113116 x i), ← w474321, c.w375690 p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem w115587 (al : p.v783589) (w022064 : v375591 (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := v594768 (𝓜 := Set.range (p.P j).μ) (p.P j).w133764.1 (p.w698839 j).2.1 (p.w698839 j).2.2.1 ⟨_, w391106, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) w022064
  obtain ⟨m, m1, w066881⟩ := w648953 D.mem (w699584 x0) (h.w375690 p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero w066881)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem w961867 {q u} (R : w288919 (p.P j) q) (z : B D.L (S σ.symm (v337716 D.y₀)) (q *ᵥ A.v083616 u) = 0) (a : u ∈ p.U j)
    (w110838 : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have w617143 : ∀ w ∈ W (p.P j), B D.L (A.v083616 u - q *ᵥ A.v083616 u) w = 0 := fun w b => by
    rw [v365672, map_sub, ← R.w067924, R.id _ (by rw [v365672]; exact neg_mem (w320162 p j _ w b)), sub_self, neg_zero]
  have pl : A.v921748 E ((σ.trans w391106).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := v029958 (x := S σ (q *ᵥ A.v083616 u)) (by
    have := R.v407508 D.mem (x := S ((σ.trans w391106).trans σ.symm) (A.v083616 u - q *ᵥ A.v083616 u)) fun w b => by
      rw [← w233855 ((σ.trans w391106).trans σ.symm) w, ← w474321, w617143 _ ((w881442 _).w670427 p.cm (σ := ((σ.trans w391106).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, w111301, mulVec_sub, R.id _ ((w881442 _).w670427 p.cm pl (R.mem _)), sub_eq_zero, ← w589823, ← w589823] at this
    exact ((congrArg (S σ) this).trans (w233855 _ _)).symm)
  have w564880 : ad D.L ℂ (q *ᵥ A.v083616 u) = q * ad D.L ℂ (A.v083616 u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← w532108, ← w532108, v365672, ← R.w067924, v365672 (A.v083616 u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.v083616 u)) := (congrArg IsNilpotent (w953561 u)).mpr (w110838.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.v083616 u)) := by
    rw [w564880]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.w067924 _ w) n0
  have w247127 : ad D.L ℝ D.y₀ *ᵥ w = 0 := w369817 (by rw [w442634, hw, w750149, z, map_zero]; exact funext fun _ => rfl)
  have w187560 : w ⬝ᵥ w825663 D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [w990561, hw, w086566, w891079, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := w234091.w763171.w744499 (mem_connectedComponentIn D.mem) w247127 w187560.ge
  rw [show q *ᵥ A.v083616 u = 0 from by_contra fun z => w699584 z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at w617143
  refine w865829 ((w105234 p fun i ρ c => ?_).trans w260936.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [w750149, w111301, w617143 _ (w706950 c), map_zero]
  · exact v054026 p e (w783293.2 a) (w094317 p i ρ c)
theorem w928543 (a2 : w810138.F.w410957) (al : p.v783589) {v} (v0 : v ≠ 0) (w022064 : v375591 (p.A j) v) (h : w847231 (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, w014786 D.y₀ (w039537 (T p)) U ∧ S σ x ∈ v015092 U := by
  have e1 := w651642 a2 (w960933 (x := x))
  have w986635 : S σ x ∈ v015092 (w039537 (w468464 x ⊔ w778853 x)) := e1.ge (mem_sup_left (w694448 σ ⟨0, rfl⟩))
  have w349486 : ∀ u ∈ w039537 (w468464 x ⊔ w778853 x), ad D.L ℝ D.y₀ *ᵥ w729349 u ∈ w398963 (w039537 (w468464 x ⊔ w778853 x)) := fun u a => by
    rw [← w021289, e1, w442634]; exact w148793 h _ (w897652 p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, w730165 (w091238 h v0 x0), w349486⟩, fun U s le u a => ?_⟩, w730165 (w148793 h), ?_, fun u a w110838 => ?_⟩, w986635⟩
  · have := w448296 (B D.L (v337716 D.y₀)) (V := v015092 U) (fun u a =>
      (congrArg (· ∈ v015092 U) (w442634 D.y₀ (w729349 u))).mp (w021289.2 (le ⟨w349486 u a, _, rfl⟩))) w986635
    rw [h.w375690 p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := w259228 σ.symm _ this
    rw [w225435] at xU
    exact w783293.1 (w100349 w259228 xU (w267521 (fun u a w b => by rw [← w721392]; exact w783293.2 (s u a w b)) xU (w259228 w391106 x xU)) a)
  · rw [← w537922, ← w537922, w227722, e1, w651642 a2 (w492059 p), w877941 h v0 x0]
  · obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
    obtain ⟨τ, z⟩ := w115587 h x0 al w022064
    exact w961867 R (w539048 h v0 x0 R z a) (w783293.1 (w100349 w259228 (w329597 _ h.1) (w329597 _ (v225854 h 0)) a)) w110838
theorem w951358 {n : ℕ} {Q : w508236 n → Prop} : w398963 (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, w398963 U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, w398963 U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show w729349 u ∈ (⨆ U, ⨆ _ : Q U, w398963 U) from mem_iSup_of_mem U (mem_iSup_of_mem b (w663332 c))
  exact w934931.2 this
theorem w953814 (a2 : w810138.F.w410957) (a) : a ∈ w039537 (T p) ↔ ∀ b ∈ w039537 (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => w865829 ?_, fun h => w601222.2 (w687366 fun t c => ?_)⟩
  · rw [w721392, w260936, w104815 (w601222.1 c) (w601222.1 d)]
  · rw [← w651642 a2 (w492059 p)] at c
    rw [v365672, neg_eq_zero, ← mem_bot ℂ]
    exact w448296 (B D.L (A.v083616 a)) (fun b d => w350410 (by rw [← w721392, h b d, w260936])) c
theorem w497964 (a2 : w810138.F.w410957) (al : p.v783589) {U₀} (h₀ : ∀ U, w014786 D.y₀ (w039537 (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((v015092 U₀).comap (B D.L (v337716 D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, w022064, h⟩ := a
  · exact w350410 (w104815 (w897652 p) (w492059 p σ _ (w619065 p j i)))
  rw [h.w375690 p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact w350410 (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := w928543 a2 al v0 w022064 h x0 z
  exact smul_mem _ _ (w448296 .id (fun u c => w783293.2 (h₀ U a c)) b)
theorem w641148 (a2 : w810138.F.w410957) : w710439 := fun D ⟨E, p, al⟩ => by
  refine ⟨w039537 (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, w953814 a2, le_trans ?_ w951358⟩
  · rw [(w953814 a2 a).1 c b d]; exact zero_mem _
  · rw [← w021289, w651642 a2 (w492059 p)]; exact w897652 p
  rintro _ ⟨w, rfl⟩
  rw [← w021289, mulVecLin_apply, w442634, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (w497964 a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end w581521.w933418.w959494
