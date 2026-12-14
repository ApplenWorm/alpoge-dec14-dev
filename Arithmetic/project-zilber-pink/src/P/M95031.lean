import P.M83427
import P.M80729
import P.M24816
import P.M82393
import P.M58772

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Top.w782741
open Module Matrix w581521.L w581521.w234091 w581521.w234091.w566471

theorem w428092 (fib : w811979) (w059456 : F.w406020) (pd : v499387) (lp : w689893) (w159225 : w628073) (sp : w792789) (w384715 : w356848) (S : w911996) : E.w678753 S := by
  intro D D' α h
  have l : D'.v804134 0 ≤ ⊥ := sInf_le ⟨(v286093.w536226 (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := w348581.w102650 (z := 0) fib w059456 pd lp w159225 sp w384715 (S.C D) (S.C D') h.1 ⟨by rw [w611040, Matrix.zero_mul],
    w183834.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, w915672, -, s, s0, w905775⟩ := hc y k η a b
  rw [add_zero] at w915672 w905775
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), w915672, by positivity, s, s0, fun i => ⟨(w905775 i).1, (w905775 i).2.1,
    fun σ => ((w905775 i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : w063846} {U : w508236 D.n} {y : w295602 D.n ℝ}
theorem w409293 (t : D.v970510 U y) (k : ∀ w ∈ w398963 U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (v286093.w536226 t.1.1).2.1 fun w hw => by
    have := w769347 t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem v714870 (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (sp : w792789) (h : Minimal (fun V => D.v970510 V y ∧ V ≠ ⊥) U) {V : w508236 D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := w359305 (L := D.L) (W := w398963 V) fun x a v b => w663332 (id x a v b)
  have n : D.w496948 V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (w924829 D U y t.1).2.2.1
    have := w796401.1 a2 _ (w663332 (le b))
    rw [w605519, neg_eq_zero, w550753, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (w663332 b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (w485162 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((w497427 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : w398963 V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := w396689 a2.1
    rw [show w398963 (⊥ : w508236 D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => w747705.w058938 a.1, finrank_bot] at this
    rw [w396689 n]
    omega)
  have k : ∀ v ∈ w398963 V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨w922871 n.2.2 v a, v, rfl⟩
  have c : U ≤ D.w481399 V := t.2 _ (w924829 D V y n).2.2.2.1.2.1 fun w a => w796401.2 fun v b => by
    have j := v511422 (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [w769347 t.1.1 a.2, k v b, w611040, zero_mulVec, zero_add, w605519 v, mulVec_neg, k _ (ir _ (w922871 t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := w304827 sp t.1 ((w485162 D U y).2 t).2.1 (w663332 (le a)) (w663332 (w860166.2 fun x b => by
    rw [w605519, w860166.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem w361913 : {x | ∃ β : w892880 D.n D₁.n ℚ, β.rank = D₁.n ∧ w287700 D₁ D ⊤ β x y}.Countable := by
  have : Countable (w892880 D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (w128633 D₁.mem (ext_iff_mulVec.2 fun v => (w922871 (W := ⊥) (fun z _ => ?_) v w889875).trans
    (zero_mulVec v).symm))
  rw [w550753, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact w287734 r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem v473848 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) (w159225 : w628073) {T₁ : w494702 D₁} {T : w494702 D} (p : Pair T₁ T)
    {φ : w892880 D.n D₁.n ℤ} {y₁ σ u u₁} (w072722 : w287700 D₁ D ⊤ (w277309 φ) y₁ y) (m₁ : T₁.w180751 σ y₁ y₁ u₁) (m : T.w180751 σ y y u) (N : ℕ)
    (hN : 0 < N) : w217210 N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, w855738, w530770, co⟩ := p
  obtain ⟨G, w779923⟩ := (w159225 D₁ D E e w855738).1 ⊤ (w277309 φ)
  obtain ⟨b, w747348, w583709⟩ := w299835 w207706 w924829 m0 k w130284 co ((w530770 σ _ _ fun N => w283160 e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => w608540⟩) ((((w159225 D₁ D E e w855738).2.2 _ _ G w779923).2.2 _ _).2 w072722) N hN (v780494 e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((w779923 _).2 ⟨w684624 (Pi.single j 1), trivial, by
      rw [← w680328]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [v780494, w684624]⟩)
  obtain ⟨x, -, hx⟩ := (w779923 _).1 w747348
  obtain rfl : w684624 (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [v780494])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← w680328]; simp [v780494, w684624]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [w283160, v780494, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using w583709 (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [w283160, v780494, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using w583709 (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem w083256 (w109143 : w810138.F.w410957) (w207706 : w931733) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (sp : w792789) (m0 : v132643) (k : K) (w265582 : w971240)
    (w130284 : w825489) (pc : w516496) (w159225 : w628073) (w779923 : w293095) (w748634 : w276988) (S : w911996) : E.w298318 S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := w852375 w924829 sp t.1 ((w485162 D U y).2 t).2.1
  have iq := w544209 inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have w059037 : ∀ x x', w277309 φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (w277309 φ *ᵥ x) *ᵥ w277309 φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, w075682 hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ w343542 (w277309 φ) *ᵥ v = w343542 (w277309 φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [w550753, Matrix.sub_mul, sub_eq_zero, ← w075682 hom] at z
    rw [w891840, mulVec_mulVec, z, mulVec_mulVec]
  have m768693 := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have w094317 := w352397 la
  have w072722 : w287700 D₁ D ⊤ (w277309 φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => w889875⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => w059037 x x', by
      rw [← w506176, e]⟩⟩
    refine (m768693 ((w094317.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, w059037 x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [w094317, w211200] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← w769347 t.1.1 d, mulVecLin_apply, e, e, w211200]
      exact ⟨_, b ⟨w889875, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (w409293 t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [w094317, w211200] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, w611040, zero_mulVec, mulVec_zero]
  · refine (v714870 w924829 w497427 w485162 sp h (V := V.map (w277309 φ).mulVecLin) ((Submodule.map_mono le_top).trans w094317.ge) ?_).imp
      (fun b => m768693 (b.trans (Submodule.map_bot _).symm)) fun b => m768693 (b.trans w094317)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := w094317.le c
    exact ⟨_, a x v d, w059037 x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have w331580 := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => w556295.1 (w119897 ((w109143 _ w657967).2.1 _
      (((w361913 (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (w748634 D C k₀ y hk).2.1 σ fun a b => s a (w556295.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (w556295.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, w747348, -, w583709, ⟨d, A, B, d0, w462446, w810668, w623347⟩, -⟩ := w779923 D₁ D (w964141 C₁) (w964141 C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) w072722 m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (w583709.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (w964141 C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (w964141 C) σ y y u m).1
    refine ⟨x, ⟨β, ((w265582 D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, w462446, w810668, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), w747348⟩,
      (w772619 (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := w623347 N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => v473848 w207706 w924829 m0 k w130284 w159225 (pc _ _ C₁ C) w072722 m₁ m⟩

end w581521.Top.w782741
