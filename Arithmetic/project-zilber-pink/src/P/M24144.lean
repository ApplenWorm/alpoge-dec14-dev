import P.M14108
import P.M72813
import P.M47845
import P.M57893
import P.M80413
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Filter Topology w581521.L NormedSpace
variable {n : ℕ} {L : w148367 n} {x h v X : Fin n → ℝ} {a : ℝ}
def v253188 (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem w740921 : Function.Injective v253188 := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold v253188 at e
  linarith))
theorem w279396.v272779 (t : w279396 L x h) (w573381 : v ∈ w654877 L h a) (h0 : v ≠ 0) : ∃ i, a = v253188 i := by
  unfold v253188
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (w187082 t.mem t.p w573381) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← w439072 t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up w573381 ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem w279396.w391106 (t : w279396 L x h) (hX : X ∈ w476996 L h) (e : ∀ u ∈ w654877 L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', w954675 L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := w240553 t.mem.2 (w319779 t.mem t.p)
  have h0 : h ∈ w476996 L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.v153280
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : w476996 L h ≤ (w654877 L h 0 ⊓ (w476996 L h).comap (w178655 L x).mulVecLin) ⊔ (w654877 L h 1 ⊔ w654877 L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.w086473 z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := w719129.2 (c.w335017 s z)
    have h3 := w187082 t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← w439072 t.mem (c.E s *ᵥ z), t.w641148 h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ w497292 hu h2, ?_⟩
      show w178655 L x *ᵥ _ ∈ w476996 L h
      rw [neg_neg] at h3
      rw [(w582246 t.mem.1).w059037, w605519]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.w695145 (w497292 hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ w476996 L h, w ⬝ᵥ w825663 L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [w519622, w605519 u, w550753, sub_mulVec, w719129.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := w371773 t.mem (by
    have h4 := h2 (w178655 L x *ᵥ d) d1
    have h5 := w187082 t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, w412036 h5 hb (by norm_num),
      w412036 h5 ha (by norm_num), add_zero, add_zero, w198395] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [w605519, mulVec_smul, w719129.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.w641148 (w497292 hb ha) (by norm_num), w605519, w719129.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (w206903 b).mul (w206903 ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), w755093, one_mul, w755093], ?_⟩
  rw [← mulVec_mulVec, w422105 (v := h) (by rw [e1, mulVec_neg, w758509, smul_mulVec, w567354]; simp), e1,
    w422105 (by rw [e2, mulVec_neg, w567354, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem w454723 {D : w063846} {b : D.w498032} {x h : w295602 D.n ℝ} (hP : w653137 b x h) (a : D.w498032)
    (ha : ∀ j, ad D.L ℝ h *ᵥ w729349 (w684624 (a.N j)) = w729349 (w684624 (a.N j))) : H.v897839 a := by
  have hx : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : w279396 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, w606677 hx.1, neg_mulVec], hP.w881442, hP.w692204⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (w729349 (φ ∘ h)) *ᵥ u = u ∧ ∀ z, w729349 (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ w476996 D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, w719129.2 (hu.trans (one_smul _ _).symm), w729349 (φ ∘ z), by
          rw [w412362, w691207, w717446]⟩⟩
        rw [w412362, ← w194913, hu]
        exact congrArg w729349 (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show w729349 (φ ∘ _) = 0 from funext fun i => by simp [w729349, w611040]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, w747348, w583709⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, w747348], fun z => ?_⟩
        convert add_mem (a2 z) (w583709 z) using 1
        funext i
        simp [w729349, w512220, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [w758509, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, w417174⟩ := t.w391106 (X := w729349 (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.v153280
    have := (h1 p ((w719129.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((w719129.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at w417174 ha
  have w022793 := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := w240553 (hg.w715738 eg hx).2 (w319779 (h := w729349 X) (hg.w715738 eg hx) (by
    rw [w417174, hg.w178655 eg, mulVec_mulVec, mul_assoc, w022793, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = v253188 i := fun s m => by
    obtain ⟨v, v0, w573381⟩ := c.w648953 s m
    have h2 := (hg.v308409 eg).w059037 (w729349 X) v
    rw [w573381, mulVec_smul, w417174, mulVec_mulVec h, w022793, one_mulVec] at h2
    exact t.v272779 (w719129.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (v253188 i) • c.E (v253188 i) := fun f =>
    (c.ext f (∑ i, f (v253188 i) • fun x : ℝ => if x = v253188 i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [w740921.eq_iff]).trans (by simp only [map_sum, map_smul, w609625.E])
  let ι : w427199 D.n ℚ →+* w427199 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have w942729 : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (v253188 i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((v253188 i - v253188 j)⁻¹ : ℚ) : ℝ) • (id - (v253188 j : ℝ) • 1)) fun j _ =>
        ⟨(v253188 i - v253188 j)⁻¹ • (ad D.L ℚ X - v253188 j • 1), by
          show _ = c.F _
          rw [w942729, map_sub, w942729, map_one, map_smul, map_sub, map_smul, map_one, c.id, w691207]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (v253188 i : ℝ) - v253188 j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (w740921.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (w740921.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.w859079 (a := v253188 4) ((ha j).trans (by rw [show v253188 4 = 1 by norm_num [v253188], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from w506176 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, w609625.E, w609625.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, w740921.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := w445618 D ((-2 * Real.log s) • w729349 X)
  rw [w758509, show (-2 * Real.log s) • ad D.L ℝ (w729349 X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [w942729, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [v253188, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (w729349 z)
    rw [show ι α *ᵥ _ = _ from w506176 _ _, w691207, w691207] at this
    rw [map_mul, map_mul]
    exact this

theorem w012609 (red : w883958) (sq : w930604) : H.w571805 := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.w304660 {y | ∃ P ∈ (PP : Set (w473129 D.n)), D.v035323 P c y} {a | H.v897839 a} w063846.w498032.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => w889875⟩ (hP.mono fun y h => ⟨⟨h.1, w889875⟩, h⟩)
    exact ⟨a, w454723 p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end w581521.w964983.G
