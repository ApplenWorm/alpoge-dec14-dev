module

public import P.M41265

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q]
  [DecidableEq Q] [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem w930260.w419207 (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.w426217 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m⟩⟩
  · have hT : (a.w426217 v₀ c q).T = 0 := funext fun z => (hM.false (c (z (.inl v₀)))).elim
    rw [w930260.w920610 F G hT]
    exact mul_nonneg (a.w068577 F G) (Real.exp_pos _).le
  classical
  have h := a.w378895 F {v₀} (Function.update (fun _ _ => m) v₀ c)
    (fun _ _ u hu v w573381 => by rw [mem_singleton.1 hu, mem_singleton.1 w573381])
    (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (a.w068577 F G))
  have h1 := w013001 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) (fun _ => a.y v₀)
    hR (by
      rintro (⟨v, w573381⟩ | p)
      · simp [mem_singleton.1 w573381, hR]
      · simpa [dist_comm] using hq p)
  rw [w848425] at h1
  have := w680041 fun v : ({v₀} : Finset a.V) => a.y v
  have : 0 ≤ Real.log (Fintype.card M) :=
    Real.log_nonneg (Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  gcongr
  linarith

def v879065.w501155 (e : v879065 A) (π : C → A) (c : C → M) (q : Q → v297605) : v879065 C where
  L := e.L ⊕ Q
  X := Sum.rec e.X fun _ => M
  w433045 := Sum.rec e.w433045 fun _ => inferInstance
  T γ z := w344779 (∀ p, z (.inr p) = c γ) * e.T (π γ) fun l => z (.inl l)
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w579066 := e.w579066

omit [Fintype A] [Fintype C] in
theorem v879065.w774410 (e : v879065 A) (π : C → A) (c : C → M) (q : Q → v297605) (z) :
    (e.w501155 π c q).v764731 z = e.v764731 fun l => z (.inl l) := by
  simp only [v879065.v764731]
  erw [Fintype.sum_sum_type]
  simp [v879065.w501155]

theorem w930260.w587317 (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (z) :
    (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  simp only [w930260.v764731]
  erw [Fintype.sum_sum_type]
  simp [w930260.w426217]

omit [Fintype A] in
private theorem w887075 (s : ℝ) (t : v879065 B) (e : v879065 A) (π : C → A) (c : C → M)
    (q : Q → v297605) {q₀ : Q} (h₀ : q q₀ = 0) (k : B → C → ℚ) :
    (v796793 s t (e.w501155 π c q) k).w671985 ((v796793 s t (e.w501155 π c fun _ : Unit => 0) k).w426217 (M := M)
      (.inr (.inr ())) (fun x => x) q) := by
  classical
  refine w930260.w671985.w071958 (Sum.elim (Sum.elim Sum.inl
      (Sum.elim (Sum.inr ∘ Sum.inl) fun _ => .inr (.inr q₀))) (Sum.inr ∘ Sum.inr))
    ?_ (fun _ _ => 1) ?_ (fun z => ?_) (fun z _ => ?_)
  · rintro ((l | l | ⟨⟩) | p) <;> simp [v796793, v879065.w501155, w930260.w426217, h₀]
  · rintro ((l | l | ⟨⟩) | p) x <;> exact x
  ·
    rw [prod_const_one, one_mul]
    refine Eq.trans ?_ (w184558 (p := ∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) _).symm
    have key : ∀ α, w344779 (∀ p, z (.inr (.inr p)) = c α) =
        w344779 (∀ p, z (.inr (.inr p)) = z (.inr (.inr q₀))) *
          w344779 (∀ _ : Unit, z (.inr (.inr q₀)) = c α) := by
      intro α
      rw [← w171781]
      congr 1
      exact propext ⟨fun H => ⟨fun p => (H p).trans (H q₀).symm, fun _ => H q₀⟩,
        fun H p => (H.1 p).trans (H.2 ())⟩
    simp only [v796793, v879065.w501155, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, mul_sum]
    exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by erw [key α]; ac_rfl
  · erw [w930260.w587317, w008458, w008458, v879065.w774410, v879065.w774410]
    exact le_rfl

omit [Fintype A] in
theorem w848388 (s : ℝ) (t : v879065 B) (e : v879065 A) (π : C → A) (c : C → M) (q : Q → v297605) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (e.w501155 π c q) k).ex F G ≤
      (v796793 s t (e.w501155 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((w887075 s t e π c q h₀ k).w222813 F hG).trans
    (w930260.w419207 F _ _ _ q hR (fun p => by simpa [v796793, v879065.w501155] using hq p) hG)

omit [Fintype A] in
open Classical in
theorem v879065.w523672 (a : ι → v879065 A) (f : P → ι) :
    (w683382 fun p => a (f p)).Loc ((w683382 a).w501155 (Prod.map f id) Prod.fst (w683382 a).d) := by
  let φ (x' : ∀ l, ((w683382 a).w501155 (Prod.map f id) Prod.fst (w683382 a).d).X l) :
      ∀ o, (w683382 fun p => a (f p)).X o :=
    Option.rec (motive := fun o => (w683382 fun p => a (f p)).X o) (x' (.inr none)) fun r =>
      if x' (.inr (some ⟨f r.1, r.2⟩)) = r.1 then x' (.inl (some ⟨f r.1, r.2⟩)) else none
  have hφ (p : P) (y : ∀ l, (a (f p)).X l) :
      φ (Sum.rec (v602423 a (f p) y) fun _ => p) = v602423 _ p y := by
    refine (w404492 (a := fun p => a (f p)) (i := p) y).2 ⟨rfl, fun j l hj => ?_, fun l => ?_⟩
    · exact ite_eq_right_iff.2 fun h => (hj h.symm).elim
    · exact (ite_eq_left_iff.2 fun h => (h rfl).elim).trans (w711972 y l)
  refine Loc.v309051 (P := fun ω : P × A => ∀ l, (a (f ω.1)).X l)
    (fun ω y => Sum.rec (v602423 a (f ω.1) y) fun _ => ω.1) (fun ω y => (a (f ω.1)).T ω.2 y)
    (fun ω x' => ?_) (K := fun x x' => w344779 (x = φ x')) ?_ (fun ω x => ?_) fun ω x y _ hK => ?_
  · change w344779 _ * (w683382 a).T (f ω.1, ω.2) _ = _
    erw [w147781, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_assoc, ← w171781]
    congr 2
    exact propext ⟨fun h => funext (Sum.rec (fun l => congrFun h.2 l) h.1),
      by rintro rfl; exact ⟨fun _ => rfl, rfl⟩⟩
  · refine w801482 (fun j => (w683382 fun p => a (f p)).d j) (fun j x x' => x j = φ x' j)
      (fun j x₁ x₂ x₁' x₂' h h' => ?_) fun _ _ => funext_iff
    rcases j with _ | ⟨p, l⟩
    · simp only [φ, h none rfl, h' (.inr none) rfl]
    · simp only [φ, h _ rfl, h' (.inr (some ⟨f p, l⟩)) rfl, h' (.inl (some ⟨f p, l⟩)) rfl]
  · rw [w147781]
    exact sum_congr rfl fun y _ => by rw [hφ]
  · rw [w154526, hφ] at hK
    subst hK
    erw [w230208, w774410]
    exact (w230208 (a := a) y).ge

omit [Fintype B] in
theorem v879065.w022749 (a : ι → v879065 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((w683382 a).w501155 (Prod.map f id) Prod.fst fun _ : Unit => 0).v957874
      fun β α => c α.1 * k β (Prod.map f id α)).Loc ((w683382 a).v957874 k) := by
  classical
  refine Loc.w757327 (fun x l => x (.inl l)) (fun l x₁ x₂ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * w344779 (x (.inl none) = f (x (.inr ()))))
    (w509897.v509008 (z := 0) fun x₁ x₂ _ _ h _ => by simp only [h (.inl none) rfl, h (.inr ()) rfl])
    (fun β x => ?_) fun β x _ => (w774410 (w683382 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  change ∑ α : P × A, c α.1 * k β (Prod.map f id α) * (w344779 (∀ u : Unit, x (.inr u) = α.1) *
      (w683382 a).T (Prod.map f id α) fun l => x (.inl l)) =
    c (x (.inr ())) * w344779 (x (.inl none) = f (x (.inr ()))) *
      ∑ ω, k β ω * (w683382 a).T ω fun l => x (.inl l)
  erw [w415553, Fintype.sum_prod_type, Fintype.sum_eq_single (show P from x (.inr ()))
    fun p hp => sum_eq_zero fun α _ => by rw [w656982 fun h => hp (h ()).symm]; ring]
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [w784055 h, mul_one, mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [w784055 fun _ => rfl]
    simp only [h, one_mul, mul_assoc]
    rfl
  · rw [w656982 h, mul_zero, zero_mul]
    refine sum_eq_zero fun α _ => ?_
    rw [Prod.map_apply, w503394 (ω := (f (x (.inr ())), id α)) (z := fun l => x (.inl l)) h]
    ring

theorem w463068 (s : ℝ) (t : v879065 B) (a : ι → v879065 A) (f : P → ι) (c : P → ℚ)
    (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (v879065.w683382 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  classical
  have hq : ∀ o, ‖(v879065.w683382 a).d o‖ ≤ R := by
    rintro (_ | ⟨i, l⟩)
    · simpa [v879065.w683382] using hR
    · exact ha i l
  refine ((w213128 t ((v879065.w523672 a f).v957874 _)).w373349.w222813 F hG).trans ?_
  refine (w848388 F s t _ _ _ _ (q₀ := none) rfl _ hR hq hG).trans ?_
  gcongr
  exact (w213128 t (v879065.w022749 a f c k)).w373349.w222813 F hG

theorem w450555 (s : ℝ) (t : v879065 B) (a : ι → v879065 A) (a' : ι' → v879065 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').w671985 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (v879065.w683382 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  have ext (Φ : ι × ι' → ℚ) (hΦ : ∀ x, q x.1 x.2 = 0 → Φ x = 0) : ∑ x : P, Φ x.1 = ∑ x, Φ x :=
    (sum_subtype (univ.filter fun x : ι × ι' => q x.1 x.2 ≠ 0) (by simp) Φ).symm.trans
      (sum_filter_of_ne fun x _ hx h0 => hx (hΦ x h0))
  have hc := w634353 s t (v879065.w683382 a') id (Prod.map (fun p : P => p.1.2) id)
    (k' := fun β α => q α.1.1.1 α.1.1.2 * k β (Prod.map (fun p : P => p.1.1) id α))
    (k := fun β α => ∑ i, k β (i, α.2) * q i α.1) fun g => sum_congr rfl fun β _ => by
      simp only [Fintype.sum_prod_type, Prod.map_apply, id, sum_mul]
      refine (ext (fun x => ∑ a, q x.1 x.2 * k β (x.1, a) * g β (x.2, a))
        fun x h0 => by simp [h0]).trans ?_
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  have w463900 : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Fintype.card_subtype_le _)
  rw [← hc]
  calc _ ≤ _ := (w213128 _ ((v879065.w105216 a' fun p : P => p.1.2).v957874 _)).w373349.w222813 F hG
    _ ≤ _ := (w167854 .refl (v879065.w958705 fun p : P => h _ _ p.2) _).w222813 F hG
    _ ≤ _ := w463068 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left w463900 (mul_nonneg Real.pi_pos.le hR)) hG.le)) (w930260.w068577 F G _)

end w357961.v174784
