import P.M69195
import P.M66587

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
open w581521.w441269 (w254209 w892880 w853093 v201174 v424999 w514042 v568754 w145145 w943200 w022185 v080436 w934137 w691908 w456900)
open w581521.W (w039537 w093127 w137743)
open w581521.w926680 (w871141)

section
variable {n r : ℕ} {L : w148367 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem w566004 (a2 : w810138.F.w410957) {V : Submodule ℂ (w295602 n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : w508236 n, v015092 U = V := by
  classical
  have lt : ∀ {u v : w295602 n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, v083616 w ∈ V ∧ v083616 w j = 1 ∧ ∀ i, v i = 0 → v083616 w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => w223935 a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : v083616 q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • v083616 w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem w279396.w472139 {e f : Fin r → w295602 n ℂ} {c : Fin r → ℂ} (t : w279396 L E A e f c) (cm : w296332 E) (w133764 : w661643 A ∧ 0 < r) (F : w890150 L E e f)
    {J : w295602 n ℝ} {μ : w509195 → Fin r → ℤ} (h : ∀ σ i, B L (v337716 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : w508236 n}
    (s : Lie.Sub L (v015092 U)) (m : ∀ σ i, S σ (e i) ∈ v015092 U) (g : ∀ W, (∀ σ, ∀ x ∈ w492572 L e f, S σ x ∈ W) → v015092 U ≤ W) :
    ∃ P : w290982 L J E A U, P.v359527 ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, w133764, fun i => ⟨t.e0 i, fun k => ⟨t.w470490 i k, t.w187845 i k⟩, t.w302158 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.w160708 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => w555336 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.v785579]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W w247127 w187560 σ i j => (F σ).elim
    (fun p => w418082 w247127 w187560 (w073974 (t.w670427 cm p (w706950 i)) (w706950 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : v921748 E σ (.refl ℂ)
  · rcases v921748.v224196 cm p.symm with k | k
    · rw [((t.w470490 i).w059037 (t.w187845 i)).congr k]; exact t.v674267 i j
    · rw [((t.w470490 i).w059037 (t.w187845 i)).conj k, show S w391106 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.v156606 i, map_neg, LinearMap.neg_apply,
        t.v674267, neg_zero]
  · exact t.w067924 F p (w073974 (w706950 i) (w582439 i)) (w073974 (w706950 j) (w582439 j))
end

variable {D : w063846} {J : w295602 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : w509195 → ι → ℤ}
  {𝔪 w123794 : Submodule ℂ (w892880 ι)} {ρ : w295602 D.n ℂ →ₗ[ℂ] w892880 ι} {U : Finset ι} {t : w427199 D.n ℚ} (R : w254209 D J E h ν 𝔪 ρ) (a2 : w810138.F.w410957)
  (l : v080436 E h ν 𝔪 w123794 U)
include R a2 l
theorem w936699 : ∃ (V : w508236 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : w290982 D.L J E A V), P.v359527 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ v015092 V ↔ ∀ σ, ρ (S σ v) ∈ w123794) ∧ ∀ x ∈ w925012 E ρ, ρ x ∈ w123794 → x ∈ v015092 V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, w731638, w969539, w120277, w393090, ⟨w002667, w817409⟩, w029795⟩ := l.gen
  choose x x1 w838305 using fun i => w977379 R (l.w942729.2.1 (w817409 i).1)
  choose y w223984 y2 using fun i => w977379 R (l.w942729.2.1 (w817409 i).2)
  have t : w279396 D.L E A x y c := ⟨fun i => (w393090 i).1, fun i z => (w393090 i).2.1 (by rw [← w838305, z, map_zero]),
    fun i => w328083 R a2 (x1 i) (by rw [w838305]; exact (w393090 i).2.2.1), fun i => w328083 R a2 (w223984 i) (by rw [y2]; exact fun p q => (w393090 i).2.2.1 q p),
    fun i => w065197 R (w367187 w598919 (x1 i)) (Submodule.smul_mem _ _ (w223984 i)) (w196634 R (by
      rw [map_smul, w838305, y2, mul_smul_comm]; exact (w393090 i).2.2.2.1)),
    fun i j => w065197 R (w575322 R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [w904744 R, w904744 R, map_smul, w838305, w838305, y2, Int.cast_smul_eq_zsmul]; exact ((w393090 i).2.2.2.2.2 j).2),
    fun i j d => w065197 R (w575322 R _ (w223984 j)) (zero_mem _) (by rw [w904744 R, w838305, y2, (((w393090 i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ v921748 E σ (.refl ℂ) → ∀ u ∈ w925012 E ρ, ∀ v ∈ w925012 E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    w065197 R (w575322 R _ b) (zero_mem _) (by rw [w904744 R, (w249330.1 a σ).resolve_left p]; simp)
  have w582664 : Lie.Sub D.L (w123794.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [w059037, R.lie]; exact w002667 _ a _ b)
  have w247127 : w492572 D.L x y ≤ w925012 E ρ := w418082 (fun u _ v b => w575322 R u b) fun i => ⟨x1 i, w223984 i⟩
  have w187560 : w492572 D.L x y ≤ w123794.comap ρ := w418082 w582664 fun i => ⟨Submodule.mem_comap.2 (by rw [w838305]; exact (w817409 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (w817409 i).2)⟩
  have w850106 : ∀ u ∈ w925012 E ρ, ρ u ∈ w123794 → u ∈ w492572 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := w029795 (a := (w492572 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, w073974 a b, w904744 R u v⟩, fun i => ⟨⟨_, w706950 i, w838305 i⟩, _, w582439 i, y2 i⟩⟩ b
    rwa [← w065197 R (w247127 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : w509195, (w123794.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ w123794 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := w566004 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have w392929 : ∀ u ∈ w492572 D.L x y, u ∈ v015092 V := fun u a => (mv u).2 fun σ => (w249330.1 (w247127 a) σ).elim (fun p => w187560 (t.w670427 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.w472139 cm ⟨⟨t.two, fun i j d => (((w393090 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, w969539⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (w223984 j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← w233855 σ (v337716 J), ← w474321, w065197 R (w575322 R (S σ.symm (v337716 J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.w375690 σ _).trans (by
        rw [map_smul, w838305, (w393090 i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), w768669, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => w176082 w582664 σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => w259228 σ _ (w392929 _ (w706950 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := w119646 R
      choose u u1 w780697 using fun σ : w509195 => w977379 R (R.ran (S σ.symm v))
      rw [w729313 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (w850106 _ (u1 σ) (by rw [w780697]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := w131665 R p (x := S σ.symm v - u σ) (by rw [map_sub, w780697, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← w589823 τ σ, w233855] at this
  exact ⟨V, r, A, P, p1, g2, g1, w120277, mv, fun u a b => w392929 u (w850106 u a b)⟩
omit a2 in
theorem w384157 (a : w691908 ρ (w514042 U) t) (i : D.v463352 D t) (j : w039537 t J = J) {V : w508236 D.n} (mv : ∀ v, v ∈ v015092 V ↔ ∀ σ, ρ (S σ v) ∈ w123794)
    (s : Lie.Sub D.L (v015092 V)) (w887069 : ∀ v ∈ v015092 V, B D.L (v337716 J) v ∈ v015092 V) : {x ∈ v202846 D.L J | x - J ∈ w398963 V} = W.w409063 D (w093127 t) := by
  have w513829 := w915505 R.mem.1
  have hb : w954675 D.L (w093127 t) := Top.U.w949582.v508012 ℝ i.2.2.1
  replace j : w093127 t *ᵥ J = J := j
  rw [W.w409063, ← w770728 R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (w369817 ((w452238 t _).trans (w729313 R fun σ => ?_)))
    rw [w226551, ← mul_one (ρ _), ← l.w723876.inv.1, ← mul_assoc, a, w879955.2 (l.w942729.2.2 _ ((mv _).1 (w021289.2 c) σ)), mul_assoc, l.w723876.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (w062206 w513829).1.le b
  have e : w093127 t *ᵥ v = v := (w841616 w513829 d (U := LinearMap.eqLocus (w093127 t).mulVecLin .id) (fun u (f : w093127 t *ᵥ u = u) w
    (g : w093127 t *ᵥ w = w) => (hb.w059037 u w).trans (by rw [f, g]; rfl)) fun w (g : w093127 t *ᵥ w = w) => (hb.w059037 J w).trans
    (by rw [j, g]; rfl)).1 (show w093127 t *ᵥ (w353116 D.L J v - J) = w353116 D.L J v - J by rw [mulVec_sub, c, j])
  refine (w841616 w513829 d (fun u f w g => w021289.1 (by rw [w059037, w442634]; exact s _ (w021289.2 f) _ (w021289.2 g))) fun w g =>
    w021289.1 (by rw [w442634]; exact w887069 _ (w021289.2 g))).2 (w021289.1 ((mv _).2 fun σ =>
      l.w499190 σ.symm _ (R.ran _) (w608342 R d.1 σ.symm) (w879955.1 ?_)))
  rw [← a, ← w226551, ← w452238, show w039537 t v = v from e]
omit R l
theorem v121055 : w456900 := fun D J E ι _ _ h ν 𝔪 ρ R w123794 U t l a i j w774495 => by
  have w513829 := w915505 R.mem.1
  obtain ⟨V, r, A, P, p1, p2, w042049, ⟨σ₀, w182631⟩, mv, w384715⟩ := w936699 R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, w510753⟩ := w063280 w513829 P
  obtain ⟨α, w456038, w475049⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, w977481 φ = w871141 α ∧ w041377 φ = w343542 α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [w456038] at inj hm hj w510753
  rw [w475049] at z im hq
  have w353001 : J' ∈ v202846 L' J' := mem_connectedComponentIn h'
  have R' : w254209 ⟨m, L', J', h'⟩ J' E h ν w123794 (ρ ∘ₗ (w871141 α).mulVecLin) := ⟨⟨w353001, R.mem.2.1, l.w942729.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (w904744 R _ _), fun k => w389935 R (x := w871141 α *ᵥ Pi.single k 1) (by
      rw [← w501138, ← w498826]; exact w613819 _), fun x => by have := w751745 R (w871141 α *ᵥ x); rwa [w226551] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (w226551 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((w510753 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := w977379 R (l.w942729.2.1 b)
      obtain ⟨x, rfl⟩ := (w510753 x).1 (w384715 x c b)
      exact ⟨x, rfl, fun σ => (w249330.1 c σ).imp_right (congrArg ρ (w226551 α σ x)).symm.trans⟩, fun σ x => by
      have := w898305 R σ (w871141 α *ᵥ S σ x)
      rwa [← hj, w226551, w226551, w474321, w225435] at this⟩
  have w731930 : ∀ (ω : w427199 D.n ℚ) (ω' : w427199 m ℚ) (f : ℂ), (∀ x, ρ (w871141 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (w871141 α *ᵥ w871141 ω' *ᵥ x) = f • ρ (w871141 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => w865829 (w729313 R fun σ => by simp only [← mulVec_mulVec, w498826, w226551, b, c])
  have qs : ∀ {k} (q : ℚ) (x : w295602 k ℂ), w871141 (q • 1 : w427199 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => w315510 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (w498826 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - w039537 α J', J', ⟨⟨⟨fun (b : J' = 0) => w182631 (funext fun k => ?_), (Top.U.w598852 P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => w865829 (inj ((w498826 α x).symm.trans
      ((congrArg v083616 e).trans (w498826 α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => w865829 (by
        simp only [← mulVec_mulVec, w721392, w498826 α, hm]), by rw [← w506176, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (w384157 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', w353001, E, r, A, P', R.mem.2.1, e2 p1, p2, w042049⟩, R'⟩
  · refine w333080 (x := S σ₀ (P'.e k)) ?_ (w699584 ((w881442 P').e0 k))
    rw [← e1, ← w375690, show v337716 J' = 0 from congrArg v337716 b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (w510753 v).1 b
    exact (w510753 _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := w811852 R b
    exact (w267705 R' a2 c d).imp fun ω' g => ⟨g.1, w731930 ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := w811852 R' b
    exact (w267705 R a2 c d).imp fun ω' g => ⟨g.1, w731930 ω' ω f g.2 e⟩
  · simpa [mul_apply, w825663, w343542, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := w774495
    obtain ⟨f, c, d, e⟩ := w811852 R b
    obtain ⟨v, w573381⟩ := w316633 R'
    refine (w267705 R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => w865829 (w729313 R fun σ => ?_))⟩
    have := g.2 (v083616 v)
    rw [u, qs, map_smul] at this
    rw [w498826, w498826, w226551, w226551, e, qs, map_smul, smul_left_injective ℂ w573381 this]

end w581521.LT.A
