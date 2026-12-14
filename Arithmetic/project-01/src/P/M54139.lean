module

public import P.M41265

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784
open Flat (w844658)
variable {A B C M Q ι ι' P : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype M] [Fintype Q] [DecidableEq Q]
  [Fintype ι] [Fintype ι'] [Fintype P] (F : Flat) {G R : ℝ}

theorem w930260.w419207 (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) (hG : 0 < G) :
    (a.w426217 v₀ c q).ex F G ≤ a.ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
  · rw [w930260.w045268 F G (funext fun z => hM.elim (c (z (Sum.inl v₀))))]
    exact mul_nonneg (w930260.w068577 F G a) (Real.exp_pos _).le
  have h := w930260.w378895 F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => m₀) v₀ c)
    (fun x _ u hu v w573381 => by rw [mem_singleton.1 hu, mem_singleton.1 w573381]) (mem_singleton_self v₀) q hG
  rw [Function.update_self] at h
  have h₁ : w844658 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) q) ≤ Real.pi * R := by
    refine (w013001 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [w848425, zero_add])
    rintro (⟨v, w573381⟩ | p)
    · simpa [mem_singleton.1 w573381] using hR
    · exact hq p
  have h₂ := w680041 fun v : ({v₀} : Finset a.V) => a.y v
  have h₃ := w930260.w068577 F G a
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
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
  refine congrArg (· + e.w579066) ((Fintype.sum_sum_type fun l => (e.w501155 π c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

theorem w930260.w587317 (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → v297605) (z) :
    (a.w426217 v₀ c q).v764731 z = a.v764731 fun v => z (.inl v) := by
  refine congrArg (· + a.w579066) ((Fintype.sum_sum_type fun l => (a.w426217 v₀ c q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

omit [Fintype A] in
private theorem w887075 (s : ℝ) (t : v879065 B) (e : v879065 A) (π : C → A) (c : C → M) (q : Q → v297605) {q₀ : Q}
    (h₀ : q q₀ = 0) (k : B → C → ℚ) : (v796793 s t (e.w501155 π c q) k).w671985
      ((v796793 s t (e.w501155 π c fun _ : Unit => 0) k).w426217 (M := M) (.inr (.inr ())) (fun x => x) q) := by
  refine w930260.w671985.w071958 (Sum.elim (Sum.map id (Sum.map id fun _ => q₀)) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
    (fun | .inl (.inl _) => id | .inl (.inr (.inl _)) => id | .inl (.inr (.inr _)) => id | .inr _ => id)
    (fun z => ?_) fun z _ => ?_
  · rintro ((l | l | l) | p)
    exacts [rfl, rfl, h₀.symm, rfl]
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((w184558 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
      (sum_congr rfl fun γ _ => (mul_left_comm ..).trans (congrArg _ ((mul_assoc ..).symm.trans ?_))))))
    refine congrArg (· * _) ((w171781 _ _).symm.trans (congrArg w344779 (propext ?_)))
    exact ⟨fun h p => (h.1 p).trans (h.2 ()), fun h => ⟨fun p => (h p).trans (h q₀).symm, fun _ => h q₀⟩⟩
  · refine ((w008458 ..).trans (Eq.symm ((w930260.w587317 ..).trans ((w008458 ..).trans ?_)))).le
    exact congrArg₂ (· + ·) rfl ((v879065.w774410 ..).trans (v879065.w774410 e π c q fun l => z (.inr l)).symm)

omit [Fintype A] in
theorem w848388 (s : ℝ) (t : v879065 B) (e : v879065 A) (π : C → A) (c : C → M) (q : Q → v297605) {q₀ : Q} (h₀ : q q₀ = 0)
    (k : B → C → ℚ) (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (hG : 0 < G) : (v796793 s t (e.w501155 π c q) k).ex F G ≤
      (v796793 s t (e.w501155 π c fun _ : Unit => 0) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) :=
  ((w887075 s t e π c q h₀ k).w222813 F hG).trans
    (w930260.w419207 F (M := M) (v796793 s t (e.w501155 π c fun _ : Unit => 0) k) (.inr (.inr ())) (fun x => x) q hR
      (fun p => (dist_zero_right _).trans_le (hq p)) hG)

omit [Fintype A] in
open Classical in
theorem v879065.w523672 (a : ι → v879065 A) (f : P → ι) :
    (w683382 fun p => a (f p)).Loc ((w683382 a).w501155 (Prod.map f id) Prod.fst (w683382 a).d) := by
  let n (p : P) (y : ∀ l, (a (f p)).X l) : ∀ l, ((w683382 a).w501155 (Prod.map f id) Prod.fst (w683382 a).d).X l :=
    Sum.rec (v602423 a (f p) y) fun _ => p
  let φ (x : ∀ l, ((w683382 a).w501155 (Prod.map f id) Prod.fst (w683382 a).d).X l) : ∀ o, (w683382 fun p => a (f p)).X o :=
    Option.rec (x (.inr none)) fun q =>
      if x (.inr (some ⟨f q.1, q.2⟩)) = q.1 then x (.inl (some ⟨f q.1, q.2⟩)) else none
  have hφ (p y) : φ (n p y) = v602423 (fun p => a (f p)) p y := (w404492 _).2
    ⟨rfl, fun j l hj => ite_eq_right hj.symm, fun l => (ite_eq_left rfl).trans (w711972 y l)⟩
  refine Loc.v309051 (fun ω => n ω.1) (fun ω => (a (f ω.1)).T ω.2) (fun ω x => ?_)
    (w801482 (w683382 fun p => a (f p)).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_)
      fun _ _ => funext_iff) (fun ω x => by simp only [hφ, w147781]) fun ω x y _ h => ?_
  · refine (congrArg _ (w147781 ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((w171781 _ _).symm.trans (congrArg w344779 (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · have e : φ x o = φ x' o := by
      rcases o with _ | q
      · exact h' (.inr none) rfl
      · exact congrArg₂ (fun (p : P) (c : Option _) => if p = q.1 then c else none)
          (h' (.inr (some ⟨f q.1, q.2⟩)) rfl) (h' (.inl (some ⟨f q.1, q.2⟩)) rfl)
    simp only [e, h o rfl]
  · obtain rfl := (w154526.1 h).trans (hφ _ _)
    exact ((w230208 (a := fun p => a (f p)) y).trans ((w774410 ..).trans (w230208 y)).symm).le

omit [Fintype B] in
theorem v879065.w022749 (a : ι → v879065 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) :
    (((w683382 a).w501155 (Prod.map f id) Prod.fst fun _ : Unit => 0).v957874 fun β α => c α.1 * k β (Prod.map f id α)).Loc
      ((w683382 a).v957874 k) := by
  refine Loc.w757327 (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => c (x (.inr ())) * w344779 (x (.inl none) = f (x (.inr ()))))
    (w509897.v509008 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, h (.inl none) rfl]) (fun β x => ?_)
    fun _ x _ => (w774410 (w683382 a) (Prod.map f id) Prod.fst (fun _ : Unit => 0) x).le
  refine Eq.trans ?_ (congrArg _ (w415553 a (k β) _).symm)
  refine (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single (α := P) (x (.inr ())) fun p hp => ?_).trans ?_)
  · exact sum_eq_zero fun ω _ => mul_eq_zero_of_right _ (mul_eq_zero_of_left (w656982 fun h => hp (h ()).symm) _)
  refine (sum_congr rfl fun ω _ => ?_).trans (mul_sum ..).symm
  refine (congrArg _ ((congrArg (· * _) (w784055 fun _ => rfl)).trans (one_mul _))).trans ?_
  by_cases h : x (.inl none) = f (x (.inr ()))
  · rw [w784055 h, mul_one, mul_assoc, h]
    rfl
  · rw [w656982 h, mul_zero, zero_mul]
    exact mul_eq_zero_of_right _ (w503394 h)

theorem w463068 (s : ℝ) (t : v879065 B) (a : ι → v879065 A) (f : P → ι) (c : P → ℚ) (k : B → ι × A → ℚ) (hR : 0 ≤ R)
    (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (v879065.w683382 fun p => a (f p)) fun β α => c α.1 * k β (Prod.map f id α)).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card P) / G) := by
  refine ((w986831 (v879065.Loc.v419109 t) (v879065.w523672 a f) _).w373349.w222813 F hG).trans
    ((w848388 F s t _ _ _ (v879065.w683382 a).d (q₀ := none) rfl _ hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((w213128 t (v879065.w022749 a f c k)).w373349.w222813 F hG) (Real.exp_pos _).le))
  rintro (_ | ⟨i, l⟩)
  · exact norm_zero.trans_le hR
  · exact ha i l

theorem w450555 (s : ℝ) (t : v879065 B) (a : ι → v879065 A) (a' : ι' → v879065 A) (q : ι → ι' → ℚ)
    (h : ∀ i i', q i i' ≠ 0 → (a' i').w671985 (a i)) (k : B → ι × A → ℚ) (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R)
    (hG : 0 < G) : (v796793 s t (v879065.w683382 a') fun β α => ∑ i, k β (i, α.2) * q i α.1).ex F G ≤
      (v796793 s t (v879065.w683382 a) k).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  classical
  let P := {p : ι × ι' // q p.1 p.2 ≠ 0}
  let k' : B → P × A → ℚ := fun β α => q α.1.1.1 α.1.1.2 * k β (α.1.1.1, α.2)
  have e : (v796793 s t (v879065.w683382 a') fun β α => ∑ i, k β (i, α.2) * q i α.1) =
      v796793 s t ((v879065.w683382 a').v663963 (Prod.map (fun p : P => p.1.2) id)) k' := by
    refine (w634353 s t (v879065.w683382 a') id _ fun f => sum_congr rfl fun β _ => ?_).symm
    have hP (g : ι × ι' → ℚ) : ∑ p : P, q p.1.1 p.1.2 * g p.1 = ∑ p : ι × ι', q p.1 p.2 * g p := by
      rw [← sum_subtype (univ.filter fun p : ι × ι' => q p.1 p.2 ≠ 0) (by simp) fun p => q p.1 p.2 * g p]
      exact sum_filter_of_ne fun _ _ => left_ne_zero_of_mul
    calc _ = ∑ p : P, q p.1.1 p.1.2 * ∑ ω, k β (p.1.1, ω) * f β (p.1.2, ω) := by
          simp only [Fintype.sum_prod_type, mul_sum, k', mul_assoc, Prod.map, id]
      _ = _ := by
          rw [hP fun p => ∑ ω, k β (p.1, ω) * f β (p.2, ω), Fintype.sum_prod_type_right, Fintype.sum_prod_type]
          refine sum_congr rfl fun i' _ => ?_
          simp only [mul_sum, sum_mul]
          exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have h₁ := (w986831 (s := s) (v879065.Loc.v419109 t) (v879065.w105216 a' fun p : P => p.1.2) k').w373349
  have h₂ := w167854 (s := s) (Relation.ReflTransGen.refl (a := t)) (v879065.w958705 fun p : P => h _ _ p.2) k'
  have h₃ := w463068 F s t a (fun p : P => p.1.1) (fun p => q p.1.1 p.1.2) k hR ha hG
  have h₄ : Real.log (Fintype.card P) ≤ Real.log (Fintype.card (ι × ι')) := by
    rcases (Fintype.card P).eq_zero_or_pos with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 (Fintype.card_subtype_le _))
  have h₅ := w930260.w068577 F G (v796793 s t (v879065.w683382 a) k)
  rw [e]
  refine ((h₁.trans h₂).w222813 F hG).trans (h₃.trans ?_)
  gcongr

end w357961.v174784
