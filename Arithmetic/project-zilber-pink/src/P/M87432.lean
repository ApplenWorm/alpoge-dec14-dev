import P.M90045

set_option autoImplicit false
noncomputable section
namespace w581521.w933418.w959494
open Matrix w581521.LT w581521.LT.A w581521.Lie w581521.L Complex Submodule
open Top (w559729 v930451)
variable {D : w063846} {E : w559729} {p : v930451 D E} {x : w295602 D.n ℂ} {𝔱 : w508236 D.n}

theorem w547644 (a2 : w810138.F.w410957) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : w509195, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, w079641⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (w079641 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem w612381 (a2 : w810138.F.w410957) (cm : w296332 E) {K : w559729} (l : K ≤ E) {c : ℂ} (h : ∀ σ : w509195, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  w547644 a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem w678284 (i : IsIntegral ℚ I) : w296332 (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem w344442 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : w661643 A) (w419095 : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ w419095 i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem w375368 (al : p.v783589) : x ∈ T p ↔ ∀ σ, B D.L (S σ (v337716 D.y₀)) x = 0 := by
  refine ⟨fun h σ => w104815 (w492059 p σ _ (w897652 p)) h, fun h => w687366 fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (w825663 D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (w084195 D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := w025910 D.mem (w320162 p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (w825663 D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := w519622 (L := D.L) t (S σ (v579514 (p.P j) i)) x
    rw [← w532108, w104815 a (w492059 p σ _ (w619065 p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, w702372⟩ := w808713 (p.P j) v0
    exact w702372 (Int.cast_eq_zero.2 (w344442 (𝓜 := Set.range (p.P j).μ) (p.P j).w133764.1 (p.w698839 j).2.1
      (Set.exists_range_iff.2 (p.w698839 j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.w375690 p.cm τ)
  simp only [w474321, w768669, w225435] at e
  refine w207064 (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [w707046, w104815 (w492059 p σ _ (w492059 p _ _ (w897652 p))) a, w589823, h]
  simp
theorem w867925 (a2 : w810138.F.w410957) (al : p.v783589) (b : w524132 D D.y₀ 𝔱) : 𝔱 = w039537 (T p) :=
  have le : 𝔱 ≤ w039537 (T p) := fun _ m => (w375368 al).2 fun σ => w267521 (V := ⊥) (fun u c w d => by
    rw [← w721392, (b.2.1 u).1 c w d]; exact w260936) (w259228 σ _ (w021289.2 b.1.2.2)) (w783293.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (w953814 a2 a).1 m c (le d)
theorem w102254 {c} (b : w524132 D c 𝔱) : D.w481399 𝔱 = 𝔱 := Submodule.ext fun a =>
  w860166.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [w605519, neg_eq_zero])).symm
theorem w407080 (a2 : w810138.F.w410957) {a} (m : a ∈ w039537 (T p)) (j i) : ∃ l ∈ E, B D.L (A.v083616 a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (w468405 p).1 m j (.refl ℂ) i
  replace e : B D.L (A.v083616 a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, w612381 a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [w474321, w111301, w768669, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((w881442 _).w470490 i k), e] at this
  exact (smul_left_injective ℂ ((w881442 _).e0 i) this).symm
theorem w415729 (a2 : w810138.F.w410957) {K : w559729} (le : K ≤ E) (j i) {Γ : Set (w295602 D.n ℚ)} (g : w039537 (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ w039537 (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.v083616 a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z w111714 => w612381 a2 p.cm le fun σ s => by
  have t := w881442 (p.P j)
  have h2 : B D.L (v579514 (p.P j) i) ((p.P j).e i) ≠ 0 := (t.v273172 i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (w295602 D.n ℂ), (∀ a ∈ Γ, A.v083616 a ∈ V) → v579514 (p.P j) i ∈ V := fun V h =>
    w121806.2 (fun u c => (span_le (p := w039537 V)).2 h (g c)) ((w651642 a2 (w492059 p)).ge (w619065 p j i))
  obtain ⟨a, m, l, lE, w702372, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.v083616 a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := w407080 a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := w407080 a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [w474321, w111301, w768669, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (v579514 (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (v579514 (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.w698839 j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (w699584 (t.e0 i)) (c2.trans (by
    rw [v365672, w707046, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (w313531 D.mem (t := w729349 a) (w369817 ((w442634 _ _).trans ((w104815 (w897652 p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have w965372 : star z ∈ E := (p.cm.2.2 w391106 z w111714).1
  have e1 := pl _ (add_mem w111714 w965372) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem w111714 w965372) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' w702372, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem w350270 {n r : ℕ} {L : w148367 n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : w290982 L J E A U} (F : P.v359527)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.v359527 := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have w617143 : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have w020316 : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at w020316
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, w768669, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, w617143, w020316, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end w581521.w933418.w959494
