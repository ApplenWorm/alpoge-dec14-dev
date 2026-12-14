import P.M35668
import P.M23029

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w749787
open MvPolynomial IntermediateField w970999
noncomputable section
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {S : w593071 k} {O V : ValuationSubring Ω}
  {x x' : S.ι → Ω} {y y' : ℤ → S.ι → Ω} {D D' : Ideal S.R}

theorem w346462 (hS : S.w733139) (l : ℕ) (h : D.IsPrime) (h' : S.I ≤ D) : S.Loc l D (S.v807956 l D) ∧ 0 < S.v807956 l D ∧
    S.v807956 l D ≤ S.d ^ (l * S.n) ∧ ∀ e, S.Loc l D e → S.v807956 l D = e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := S.w724722 hS l h h'
  have : S.v807956 l D = e := h4 _ (Nat.sInf_mem (s := {e | S.Loc l D e}) ⟨e, h3⟩)
  rw [this]
  exact ⟨h3, h1, h2, fun e' he => (h4 e' he).symm⟩
theorem w838544 (h : D.IsPrime) (h' : S.I ≤ D) (l : ℕ) : (S.push^[l] D).IsPrime ∧ S.I ≤ S.push^[l] D ∧
    (S.v445937 (S.push^[l] D) ↔ S.v445937 D) := by
  induction l with
  | zero => exact ⟨h, h', Iff.rfl⟩
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    have := ih.1
    exact ⟨Ideal.comap_isPrime _ _, fun P hP => ih.2.1 (S.maps P hP), (S.w027197 ih.1 ih.2.1).trans ih.2.2⟩
theorem w835282 (hS : S.w733139) (h : D.IsPrime) (h' : S.I ≤ D) (a b : ℕ) :
    S.v807956 (a + b) D = S.v807956 a D * S.v807956 b (S.push^[a] D) ∧ S.v807956 0 D = 1 := by
  have hp := w838544 h h' a
  refine ⟨(w346462 hS _ h h').2.2.2 _ (S.w735781 hS (w346462 hS a h h').1 (w346462 hS b hp.1 hp.2.1).1), ?_⟩
  have := w346462 hS 0 h h'
  have h2 := this.2.2.1
  rw [zero_mul, pow_zero] at h2
  exact le_antisymm h2 this.2.1
omit [IsAlgClosed k] in
theorem w713358 {ι : Type} {t : ι → Ω} (hO : Over k O) (ht : ∀ i, t i ∈ O) (P : MvPolynomial ι k) : aeval t P ∈ O :=
  v830809 hO ht (w463202 t P)
omit [IsAlgClosed k] in
theorem w642329 (h : w082618 O x D) (l : ℕ) : w082618 O (S.v987712^[l] x) (S.push^[l] D) := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, fun i => w713358 ih.1 ih.2.1 _, fun P => (ih.2.2 (bind₁ S.F P)).trans ?_⟩
    rw [aeval_bind₁]; rfl
omit [IsAlgClosed k] in
theorem w717419 (h : S.w323147 y) (b : ℤ) (l : ℕ) : S.v987712^[l] (y b) = y (b - l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, ← h.2 (b - (l + 1 : ℕ))]
    congr 2; push_cast; ring
omit [IsAlgClosed k] in
theorem v551651 (h : S.v307400 y y') (b : ℤ) : ∃ l₀ : ℕ, ∀ l ≥ l₀, S.v987712^[l] (y' b) = S.v987712^[l] (y b) := by
  obtain ⟨a, ha⟩ := h.meet
  refine ⟨(b - a).toNat, fun l hl => ?_⟩
  rw [w717419 h.w403974, w717419 h.w798946, show b - l = a - ((a - (b - l)).toNat : ℤ) by omega, ← w717419 h.w403974,
    ← w717419 h.w798946, ha]
theorem w912447 (h : S.w662836 x) (h' : S.w662836 x') {l l' : ℕ} (he : S.v987712^[l] x = S.v987712^[l'] x') (a : Ω) :
    IsIntegral (w510753 k x) a ↔ IsIntegral (w510753 k x') a := by
  have : ∀ (x : S.ι → Ω) (l : ℕ), S.w662836 x → (IsIntegral (w510753 k x) a ↔ IsIntegral (w510753 k (S.v987712^[l] x)) a) := fun x l h =>
    ⟨w821641 (w045944 h l),
      w821641 fun j => isIntegral_algebraMap (x := (⟨_, w029557 x l j⟩ : w510753 k x))⟩
  rw [this x l h, this x' l' h', he]
omit [IsAlgClosed k] in
theorem w097913 (P : MvPolynomial (ℤ × S.ι) k) : ∀ᶠ b in Filter.atTop, ∃ P' : S.R, ∀ w : ℤ → S.ι → Ω, S.w323147 w →
    aeval (fun p : ℤ × S.ι => w p.1 p.2) P = aeval (w b) P' := by
  have hX : ∀ (l : ℕ) (i), ∃ P' : S.R, ∀ x : S.ι → Ω, S.v987712^[l] x i = aeval x P' := fun l => by
    induction l with
    | zero => exact fun i => ⟨X i, fun x => by simp⟩
    | succ l ih =>
      intro i
      obtain ⟨P, hP⟩ := ih i
      exact ⟨bind₁ S.F P, fun x => by rw [Function.iterate_succ_apply, hP, aeval_bind₁]; rfl⟩
  induction P using MvPolynomial.induction_on with
  | C a => exact Filter.Eventually.of_forall fun b => ⟨C a, fun w _ => by simp⟩
  | add p q hp hq =>
    filter_upwards [hp, hq] with b ⟨p', h1⟩ ⟨q', h2⟩
    exact ⟨p' + q', fun w hw => by rw [map_add, map_add, h1 w hw, h2 w hw]⟩
  | mul_X p n hp =>
    filter_upwards [hp, Filter.eventually_ge_atTop n.1] with b ⟨p', h1⟩ hb
    obtain ⟨q', h2⟩ := hX (b - n.1).toNat n.2
    refine ⟨p' * q', fun w hw => ?_⟩
    rw [map_mul, map_mul, h1 w hw, ← h2, w717419 hw, aeval_X, show b - ((b - n.1).toNat : ℤ) = n.1 by omega]
theorem w368469 [IsAlgClosed Ω] (w976298 : S.w851393 Ω) (h : S.w323147 y) (h' : S.w323147 y') :
    ∃ τ : Ω ≃ₐ[k] Ω, ∀ b, τ ∘ y b = y' b := by
  have ha : ∀ w : ℤ → S.ι → Ω, S.w323147 w → Algebra.IsAlgebraic (v460242 k fun p : ℤ × S.ι => w p.1 p.2) Ω := fun w hw =>
    w532189 (adjoin.mono k _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨(0, i), rfl⟩)) (w976298 _ (hw.1 0))
  obtain ⟨τ, hτ⟩ := w240783 (k := k) (Ideal.ext fun P => by
    obtain ⟨b, P', hP⟩ := (w097913 (Ω := Ω) P).exists
    have := SetLike.ext_iff.1 ((h.1 b).trans (h'.1 b).symm) P'
    simp only [w001567, RingHom.mem_ker] at this ⊢
    rw [hP y h, hP y' h', this]) (ha y h) (ha y' h')
  exact ⟨τ, fun b => funext fun i => congrFun hτ (b, i)⟩
omit [IsAlgClosed k] in
theorem w170222 {ι L : Type} [Field L] [Algebra k L] (f : L →ₐ[k] Ω) (w : ι → L) : w001567 k (f ∘ w) = w001567 k w := by
  ext P
  simp only [w001567, RingHom.mem_ker]
  rw [show aeval (f ∘ w) P = f (aeval w P) from (comp_aeval_apply w f P).symm, map_eq_zero]
omit [IsAlgClosed k] in
theorem w388476 {ι : Type} (τ : Ω ≃ₐ[k] Ω) (w : ι → Ω) : w001567 k (τ ∘ w) = w001567 k w := w170222 (τ : Ω →ₐ[k] Ω) w
theorem w970564 (h : S.w323147 y) (τ : Ω ≃ₐ[k] Ω) (c : ℤ) : S.w323147 fun b => τ ∘ y (b + c) := by
  refine ⟨fun b => (w388476 τ _).trans (h.1 _), fun b => ?_⟩
  show S.v987712^[1] (τ ∘ y (b + 1 + c)) = τ ∘ y (b + c)
  rw [w876310, w717419 h]
  congr 2; push_cast; ring
theorem w165087 (hS : S.w733139) (h : S.v307400 y y') (τ : Ω ≃ₐ[k] Ω) (c : ℤ) :
    S.v307400 (fun b => τ ∘ y (b + c)) fun b => τ ∘ y' (b + c) :=
  w593071.v307400.w790660 S hS h (w970564 h.w403974 τ c) (w970564 h.w798946 τ c) c fun b => by
    rw [← Sum.comp_elim, w388476]
omit [IsAlgClosed k] in
theorem w087213 (h : S.w323147 y) : S.v307400 y y :=
  ⟨h, h, ⟨0, rfl⟩, ∅, Set.finite_empty, fun _ _ _ _ _ _ _ _ _ => ⟨fun a ha => ⟨a, ha, rfl⟩, fun a ha => ⟨a, ha, rfl⟩⟩⟩
theorem w236851 [IsAlgClosed Ω] (w976298 : S.w851393 Ω) (h : S.v893965 x) (h' : S.v893965 x') (hc : w082618 V x D) (hc' : w082618 O x' D') (hle : D ≤ D') :
    ∃ τ : Ω ≃ₐ[k] Ω, τ ∘ x = x' ∧ w098372 k x V (O.comap (τ : Ω →+* Ω)) := by
  obtain ⟨τ, hτ⟩ := w240783 (k := k) (h.trans h'.symm) (w976298 _ h) (w976298 _ h')
  rw [← hτ] at hc'
  have h0 := (w728930 τ _ _).2 hc'
  obtain ⟨ρ, h1, h2⟩ := w113447 (V := V) (O := O.comap (τ : Ω →+* Ω)) (w510753 k x) (w101760 h) (w995120 (w976298 _ h))
    (fun a ha => by obtain ⟨P, rfl⟩ := w672670.1 ha; exact w713358 hc.1 hc.2.1 P)
    (fun a ha => by obtain ⟨P, rfl⟩ := w672670.1 ha; exact w713358 h0.1 h0.2.1 P)
    (fun a ha w573381 => by obtain ⟨P, rfl⟩ := w672670.1 ha; exact (h0.2.2 P).1 (hle ((hc.2.2 P).2 w573381)))
  refine ⟨τ * ρ, ?_, fun a ha w573381 => (w717867 _ _ _).2 ((w717867 (τ : Ω →+* Ω) O (ρ a)).1 (h2 a ha w573381))⟩
  rw [← hτ]; funext i
  show τ (ρ (x i)) = τ (x i)
  rw [h1 _ (Algebra.subset_adjoin ⟨i, rfl⟩)]
theorem w243721 [IsAlgClosed Ω] (w976298 : S.w851393 Ω) (h : S.v893965 x) (hc : w082618 O x D') (hD : D.IsPrime) (hI : S.I ≤ D)
    (hle : D ≤ D') : ∃ V, w082618 V x D ∧ w098372 k x V O := by
  obtain ⟨V, hV⟩ := w426968 x hD (h.le.trans hI)
  obtain ⟨τ, h1, h2⟩ := w236851 w976298 h h hV hc hle
  have h3 : ∀ i, τ.symm (x i) = x i := fun i => τ.symm_apply_eq.2 (congrFun h1 i).symm
  refine ⟨V.comap (τ.symm : Ω →+* Ω), (w728930 τ.symm _ _).2 (by rwa [show τ.symm ∘ x = x from funext h3]),
    fun a ha w573381 => ?_⟩
  have := (w717867 _ _ _).1 (h2 _ (v553281 h3 ha) ((w717867 _ _ _).1 w573381))
  simpa using this
theorem w320139 (h : S.v893965 x) (ha : Algebra.IsAlgebraic (S.w397363 x) Ω) : S.w851393 Ω := fun x' h' => by
  have e1 := trdeg_add_eq k (S.w397363 x) (A := Ω)
  have e2 := trdeg_add_eq k (S.w397363 x') (A := Ω)
  have w694113 : Algebra.trdeg k (S.w397363 x) = S.n := (S.w023851 (w474246 h)).1 h
  have w033666 : Algebra.trdeg k (S.w397363 x') = S.n := (S.w023851 (w474246 h')).1 h'
  rw [trdeg_eq_zero (A := Ω), w694113] at e1
  rw [w033666, ← e1, add_comm, add_comm _ 0, Cardinal.add_nat_inj] at e2
  exact trdeg_eq_zero_iff.1 e2
theorem w443326 (S : w593071 k) (l : ℕ) : S.push^[l] S.I = S.I := by
  obtain ⟨L, _, _, w, hw, -⟩ := S.w211147
  have := w632849 w l
  rw [(w346111 (w474246 hw) l).2 hw, hw] at this
  exact this.symm
theorem w536584 (hS : S.w733139) : {c | S.v445937 c ∧ S.w103285 c}.Finite := by
  obtain ⟨Δ, h1, -, h2, -⟩ := S.w083658 hS
  exact (S.w260724 (g := bind₁ S.F Δ) fun h => h1 ((w443326 S 1).le h)).subset fun c hc =>
    ⟨hc.1, h2 c hc.1.1 hc.1.2.1 hc.2⟩
omit [IsAlgClosed k] in
theorem w649958 {l l' : ℕ} (h : l ≤ l') : S.w305471 O l x ⊆ S.w305471 O l' x := fun w hw => by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact ⟨hw.1, by rw [Function.iterate_add_apply, Function.iterate_add_apply, hw.2.1], hw.2.2⟩
theorem w564741 [IsAlgClosed Ω] (hS : S.w733139) (h : S.v893965 x) (hc : w082618 V x D) (hc' : w082618 O x D') (hb : w098372 k x V O) {l : ℕ}
    (h₁ : x' ∈ S.w305471 O l x) (h₂ : x' ∉ S.w305471 V l x) : S.v807956 l D < S.v807956 l D' := by
  have hX : ∀ (w : S.ι → Ω) (i), IsIntegral (w510753 k w) (w i) := fun w i => by simpa using w463202 (k := k) w (X i)
  rw [← (w346462 hS l (w394854 hc).1 ((w474246 h).trans (w394854 hc).2)).1 Ω x V h hc,
    ← (w346462 hS l (w394854 hc').1 ((w474246 h).trans (w394854 hc').2)).1 Ω x O h hc']
  refine Set.ncard_lt_ncard ⟨fun w hw => ⟨hw.1, hw.2.1, fun i => hb _ ?_ (hw.2.2 i)⟩, fun hs => h₂ (hs h₁)⟩
    ((S.w467770 l _).subset fun w hw => ⟨hw.1, hw.2.1⟩)
  exact ((w912447 hw.1 (w474246 h) hw.2.1 _).1 (hX w i)).sub (hX x i)
omit [IsAlgClosed k] in
theorem w841934 (τ : Ω ≃ₐ[k] Ω) (x : S.ι → Ω) : S.w397363 (τ ∘ x) = (S.w397363 x).map (τ : Ω →ₐ[k] Ω) := by
  rw [w593071.w397363, w593071.w397363, adjoin_map, Set.range_comp]; rfl
omit [IsAlgClosed k] in
theorem w665931 (τ : Ω ≃ₐ[k] Ω) (h : S.w581013 x x' D) : S.w581013 (τ ∘ x) (τ ∘ x') D := by
  intro O D' h1 h2 h3 a ha
  rw [w841934] at ha ⊢
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨r, b, hb, e⟩ := h _ D' h1 h2 ((w728930 τ _ _).2 h3) a ha
  refine ⟨r, τ b, ⟨b, hb, rfl⟩, ?_⟩
  rw [← map_pow] at e
  have := le_antisymm ((w042375 _ _ _ _).1 e.le) ((w042375 _ _ _ _).1 e.ge)
  simpa using this
omit [IsAlgClosed k] in
theorem w300906 {C : Set (Ideal S.R)} {i : ℕ} (h : S.v810589 C (S.push^[i] D)) : S.v810589 C D := fun j c hc e =>
  h (i + j) c hc (by rw [Function.iterate_add_apply, e])

end
end w955610.w749787
