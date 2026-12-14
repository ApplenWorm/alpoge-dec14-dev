module

public import P.M85612
public import P.M31835

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
open Flat (w844658)
variable {A B M ι κ : Type} [Fintype M] [Fintype ι] [Fintype κ] (F : Flat) {s G R : ℝ}

theorem w936060 (a : w930260) (v₀ : a.V) (c : a.X v₀ → M) [Nonempty M] (Y : M → w930260) (hY : ∀ m, (Y
    m).T ≠ 0)
    (hR : 0 ≤ R) (hq : ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG : 0 < G) : (a.v509552 v₀ c Y).ex F
        G ≤
      (a.w998683 v₀ fun x => (Y (c x)).w830936 F).ex F G * Real.exp (Real.pi * R * Real.log (Fintype.card
          M) / G) := by
  classical
  have key := w930260.w318017 F a {v₀}
    (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun _ _ u hu w hw => by rw [mem_singleton.1 hu, mem_singleton.1 hw]) (mem_singleton_self v₀) Y
        hY hG
  rw [Function.update_self] at key
  have hV : w844658 (Sum.elim (fun v : ({v₀} : Finset a.V) => a.y v) fun p : Σ m, (Y m).V => (Y p.1).y
      p.2) ≤
      Real.pi * R := by
    refine (w013001 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [w848425, zero_add])
    rintro (⟨v, w573381⟩ | ⟨m, v⟩)
    · simpa [mem_singleton.1 w573381] using hR
    · exact hq m v
  have h0 := w680041 fun v : ({v₀} : Finset a.V) => a.y v
  have hl := Real.log_natCast_nonneg (Fintype.card M)
  refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (w930260.w068577 ..))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hl) hG.le

open Classical in
def w759487 (Y : M → w930260) : v879065 M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := w930260.w088085 (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  w579066 := 0

def w768962 (Y : M → w930260) (m : M) (y : ∀ v, (Y m).X v) : ∀ p, (w759487 Y).X p :=
  fun p => v602423 (fun m => v791700 (Y m)) m y (some p)

theorem w037116 (Y : M → w930260) (m : M) (z) : (w759487 Y).T m z = ∑ y, w344779 (z = w768962 Y m y) * (Y m).T y :=
    by
  have key := w147781 (fun m => v791700 (Y m)) (m, ()) fun | none => m | some p => z p
  refine ((ite_eq_left rfl).symm.trans key).trans (sum_congr rfl fun y _ => ?_)
  refine congrArg (w344779 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  funext o
  cases o <;> rfl

theorem w351606 (Y : M → w930260) (m : M) (y) : (Y m).w579066 + (w759487 Y).v764731 (w768962 Y m y) = (Y m).v764731 y
    := by
  have h := Fintype.sum_option fun o => (w683382 fun m => v791700 (Y m)).wt o (v602423 _ m y o)
  refine Eq.trans ?_ (w230208 (a := fun m => v791700 (Y m)) y)
  exact (add_assoc ..).symm.trans (congrArg (· + (0 : ℝ)) h.symm)

theorem w436802 (a : ι → v879065 A) (g : ι → ℝ) (z) :
    (w683382 fun i => (a i).up (g i)).v764731 z = (w683382 a).v764731 z + g (z none) := by
  have h1 := Fintype.sum_option fun o => (w683382 fun i => (a i).up (g i)).wt o (z o)
  have h2 := Fintype.sum_option fun o => (w683382 a).wt o (z o)
  refine (add_zero _).trans (h1.trans (Eq.symm ?_))
  exact (congrArg (· + g (z none)) ((add_zero _).trans h2)).trans (add_right_comm ..)

variable (a : ι → v879065 A) (c : ι → M) (Y : M → w930260)

def w795022 : v879065 (ι × A) := ((w683382 fun i => (a i).up (Y (c i)).w579066).mul (w759487 Y)).v663963 fun ω => (ω, c
    ω.1)

theorem w056536 (hc : ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (w683382 fun i => w453731 (a i) (Y (c i))).Loc (w795022 a c Y) := by
  refine w595254 (e := w795022 a c Y)
    (fun i y => Sum.rec (v602423 a i fun l => y (.inl l)) (w768962 Y (c i) fun v => y (.inr v))) (fun ω
        x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i,
        l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (w404492 _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (w147781 a ω fun l => x (.inl l)) (w037116 Y (c ω.1) fun l => x (.inr
      l))).trans
      ((w968454 (X := (w453731 (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ =>
          ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((w171781 ..).symm.trans (congrArg w344779
        (propext ?_))))
    refine ⟨fun h => funext ?_, by rintro rfl; exact ⟨rfl, rfl⟩⟩
    rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · refine Eq.ge ((w974871 (w683382 fun i => (a i).up (Y (c i)).w579066) (w759487 Y) _).trans ?_)
    refine (congrArg (· + _) (w436802 a (fun i => (Y (c i)).w579066) (v602423 a i fun l => y (.inl
        l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (w230208 _) (w351606 ..)).trans (w710189
        ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [w848586 _ hj l, w848586 (a := fun m => v791700 (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [w711972 _ l, w711972 (a := fun m => v791700 (Y m)) _ v]

variable [Fintype A] [Fintype B]

theorem w932647 (t : v879065 B) (k : B → ι × A → ℚ) :
    (v796793 s t (w795022 a c Y) k).w671985 ((v796793 s t (w683382 a) k).v509552 (.inr none) c Y) := by
  refine w930260.w671985.w071958
    (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
        fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl
        fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h : z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _ * (w759487 Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := w503394 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine Eq.le ((w008458 ..).trans (Eq.symm ((w190916.w172641 ..).trans
      ((congrArg (· + _) (w008458 ..)).trans ?_))))
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((w974871 _ (w759487 Y) _).trans ?_)))
    exact (congrArg (· + _) (w436802 a (fun i => (Y (c i)).w579066) _)).trans
      ((add_assoc ..).trans (congrArg _ (congrArg _ (add_zero _))))

theorem w313667 [Nonempty M] (t : v879065 B) (k : B → ι × A → ℚ) (hc : ∀ i j, (Y (c j)).V → c j
    = c i → j = i)
    (hY : ∀ m, (Y m).T ≠ 0) (hR : 0 ≤ R) (hq : ∀ m v, ‖(Y m).y v‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (w683382 fun i => w453731 (a i) (Y (c i))) k).ex F G ≤
      (v796793 s t (w683382 fun i => (a i).up ((Y (c i)).w830936 F)) k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card M) / G) := by
  have w220614 : ((v796793 s t (w683382 a) k).w998683 (.inr none) fun x => (Y (c x)).w830936 F).w671985
      (v796793 s t (w683382 fun i => (a i).up ((Y (c i)).w830936 F)) k) := by
    refine w930260.w671985.w071958 id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ =>
        ?_
    · rw [prod_const_one, one_mul]
      rfl
    · refine ((w190916.w515109 ..).trans ((congrArg (· + _) (w008458 ..)).trans
        ((add_assoc ..).trans ?_))).le
      exact Eq.symm ((w008458 ..).trans (congrArg _ (w436802 a (fun i => (Y (c i)).w830936 F) _)))
  have step := (w986831 (s := s) (Loc.v419109 t) (w056536 a c Y hc) k).w373349.trans (w932647 a
      c Y t k)
  have w305471 := w936060 F (v796793 s t (w683382 a) k) (.inr none) c Y hY hR
    (fun m v => (dist_zero_right _).trans_le (hq m v)) hG
  exact ((step.w222813 F hG).trans w305471).trans
    (mul_le_mul_of_nonneg_right (w930260.w671985.w222813 F w220614 hG) (Real.exp_pos _).le)

private def v122109 : w930260 := { w930260.v791575 Unit (Empty.elim : Empty → v297605) with T := fun _ => 1 }

private theorem w363660 (e : v879065 A) : e.w671985 (w453731 e v122109) := by
  refine w671985.w071958 (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z
        => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((w710189 ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans
      (add_zero _)))

omit [Fintype A] in
private theorem w204390 (e : v879065 A) (c c' : ℝ) : (e.up c).up c' = e.up (c + c') :=
  congrArg (fun w => { e with w579066 := w }) (add_assoc ..)

theorem w757358 {r r' : v879065 A} {Y : w930260} (h : r'.w671985 (w453731 r Y)) (hY : Y.T ≠ 0) (hR : 0
    ≤ R)
    (hq : ∀ v, ‖Y.y v‖ ≤ R) (hG : 0 < G) (w : ℝ) (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix
        (Option κ) ι ℚ) :
    (w482381 s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (w482381 s (fun o => o.elim (r.up (w + Y.w830936 F)) b) a m).ex F G * Real.exp (Real.pi * R *
          Real.log 2 / G) := by
  have h1 : v122109.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2 : v122109.w830936 F = 0 := w190916.w940219 F ⟨Empty.elim⟩ h1
  have key := w313667 F (s := -s) (fun o : Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ v122109 Y) (w683382 a) (fun α β => w344779 (β.2 = α.2) * m β.1 α.1)
    (by rintro (_ | i) (_ | j) v w573381; exacts [rfl, v.elim, absurd w573381 Bool.false_ne_true, v.elim])
    (by rintro (_ | _); exacts [hY, h1]) hR (by rintro (_ | _) v; exacts [hq v, v.elim]) hG
  rw [← w821707, ← w821707, Fintype.card_bool, Nat.cast_ofNat] at key
  rw [w657224, w657224, w930260.w079485, w930260.w079485, mul_assoc]
  refine mul_le_mul_of_nonneg_left (((w167854 (w958705 ?_) (w671985.v419109 _) _).w222813 F hG).trans
      (key.trans
    (mul_le_mul_of_nonneg_right ((w167854 (w958705 ?_) (w671985.v419109 _) _).w222813 F hG) (Real.exp_pos
        _).le)))
    (Real.exp_pos _).le
  · rintro (_ | k)
    exacts [w634696 r Y w ▸ h.up le_rfl, w363660 _]
  · rintro (_ | k)
    · exact w204390 r w _ ▸ w671985.v419109 _
    · simpa [v879065.up, h2] using w671985.v419109 (b k)

end w357961.v174784.w356819
