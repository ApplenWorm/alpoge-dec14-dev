import P.M04453

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

open w916601 in
theorem w040982 : w950603 := by
  intro _ _ w758293 w868476 hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, w217862⟩ := w868476 L Ω F S T hT
  obtain ⟨sp, w257393⟩ := w217862 M
  obtain ⟨p, hp⟩ := w758293 L Ω F t hB X b S M hM T hT
  obtain ⟨w784412, w817746⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (w257393 p)
  have w230514 := hM.tow398337
  have w714537 : ∀ β : D.v801653.w931005, (S.w224517 (S.w341588 T β)).1 ∈ T → (M.v809484 D sp p).par β = p (S.w341588 T β) :=
    fun β h => if_pos h
  have w521620 : ∀ β : D.v801653.w931005, (S.w224517 (S.w341588 T β)).1 ∉ T → (M.v809484 D sp p).par β = M.par (S.w341588 T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.w931005, η ∈ S.v259673 → (S.w224517 η).1 ∈ T → S.w278090 η ≠ η → ∃ c : Ω, M.v (S.w278090 η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ w553964 (b.1 c) = M.v113546 η ∧ p η * p (S.w278090 η) = algebraMap Ω F c := by
    intro η hη hj w713276
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 w713276
    have w044520 : S.w278090 η ∈ S.v259673 := (w171717 S η).resolve_left w713276
    have w316654 : (S.w224517 (S.w278090 η)).1 ∈ T := by rw [w206107]; exact hj
    have h1 : M.v (S.w278090 η).1 (p (S.w278090 η)) = 1 := ((hp _ w044520 w316654).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.w278090 η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, w230514.ext] at this
    exact this
  have w223094 : ∀ β : D.v801653.w931005, (S.w224517 (S.w341588 T β)).1 ∈ T →
      (β ∈ D.v801653.v259673 ↔ S.w278090 (S.w341588 T β) ≠ S.w341588 T β) := by
    intro β hj
    have hf : S.w341588 T (D.w224517 β) = S.w278090 (S.w341588 T β) := (D.spec β).trans (w001166 hj)
    rw [D.v801653.w842525]
    constructor
    · intro h e; apply h; apply w982521; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.w341588 T) e
  have w440534 : ∀ β : D.v801653.w931005, (S.w224517 (S.w341588 T β)).1 ∉ T → (β ∈ D.v801653.v259673 ↔ S.w341588 T β ∈ S.v259673) := by
    intro β hj
    have hf : S.w341588 T (D.w224517 β) = S.w224517 (S.w341588 T β) := (D.spec β).trans (w089558 hj)
    rw [D.v801653.w842525, S.w842525]
    constructor
    · intro h e; apply h; apply w982521; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.w341588 T) e
  let e : (M.v809484 D sp p).v200799 M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.w341588 T, w982521⟩
      fst := fun _ => rfl
      w069986 := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      w236986 := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have w291484 : w398337 b.1 (M.v809484 D sp p).tow815563 :=
    { ext := fun i c => w230514.ext i.1 c
      inj := fun i j h => Subtype.ext (w230514.inj (h : M.v i.1 = M.v j.1))
      w315292 := fun i => w230514.w315292 i.1
      w574632 := fun i => w230514.w574632 i.1
      w369072 := fun i => w230514.w369072 i.1
      w156057 := fun i => w230514.w156057 i.1
      w429765 := fun i => w230514.w429765 i.1
      frame := fun i => w230514.frame i.1 }
  have w484628 : ∀ β : D.v801653.w931005, (M.v809484 D sp p).par β ∈ (M.v809484 D sp p).v129527 β ∧
      β.2.v121985 ((M.v809484 D sp p).red β.1 ((M.v809484 D sp p).par β)) = 1 ∧
      (β ∈ D.v801653.v259673 → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.v809484 D sp p).par β * (M.v809484 D sp p).par (D.v801653.w224517 β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.w224517 (S.w341588 T β)).1 ∈ T
    · have hf : S.w341588 T (D.w224517 β) = S.w278090 (S.w341588 T β) := (D.spec β).trans (w001166 hj)
      have hη := w360343 (η := S.w341588 T β) β.1.2 hj
      obtain ⟨⟨hs1, w344415, w874173⟩, -⟩ := hp _ hη hj
      have w677075 : M.v (S.w278090 (S.w341588 T β)).1 (p (S.w341588 T β)) ≤ 1 := by
        by_cases w713276 : S.w278090 (S.w341588 T β) = S.w341588 T β
        · rw [w713276, w344415]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj w713276
          rw [hc]; exact hc1.le
      rw [w714537 β hj]
      refine ⟨⟨fun x hx => hs1 x (((w257393 p β x).trans (iff_of_eq (if_pos hj))).mp hx), w344415.le, ?_⟩, w874173, ?_⟩
      · change M.v (S.w341588 T (D.w224517 β)).1 (p (S.w341588 T β)) ≤ 1
        rw [hf]; exact w677075
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((w223094 β hj).mp hb)
        have hj2 : (S.w224517 (S.w341588 T (D.w224517 β))).1 ∈ T := by rw [hf, w206107]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.w341588 T β) * (M.v809484 D sp p).par (D.w224517 β) = _
        rw [w714537 _ hj2, hf]
        exact hpc
    · have hf : S.w341588 T (D.w224517 β) = S.w224517 (S.w341588 T β) := (D.spec β).trans (w089558 hj)
      obtain ⟨⟨hs1, w344415, w874173⟩, w122819, w696009⟩ := hM.par (S.w341588 T β)
      rw [w521620 β hj]
      refine ⟨⟨fun x hx => hs1 x (((w257393 p β x).trans (iff_of_eq (if_neg hj))).mp hx), w344415, ?_⟩, w122819, ?_⟩
      · change M.v (S.w341588 T (D.w224517 β)).1 (M.par (S.w341588 T β)) ≤ 1
        rw [hf]; exact w874173
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := w696009 ((w440534 β hj).mp hb)
        have hj2 : (S.w224517 (S.w341588 T (D.w224517 β))).1 ∉ T := by rw [hf, S.w460929]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.w341588 T β) * (M.v809484 D sp p).par (D.w224517 β) = _
        rw [w521620 _ hj2, hf]
        exact hpc
  refine ⟨D.v801653, M.v809484 D sp p, e, ⟨w291484, w784412, w484628, w817746⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change w553964 (M.v (S.w341588 T (D.w224517 β)).1 ((M.v809484 D sp p).par β)) =
      if (S.w224517 (S.w341588 T β)).1 ∈ T then M.v113546 (S.w341588 T β) else M.v725453 (S.w341588 T β)
    by_cases hj : (S.w224517 (S.w341588 T β)).1 ∈ T
    · have hf : S.w341588 T (D.w224517 β) = S.w278090 (S.w341588 T β) := (D.spec β).trans (w001166 hj)
      have hη := w360343 (η := S.w341588 T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((w223094 β hj).mp hb)
      rw [if_pos hj, hf, w714537 β hj, hc, hlg]
    · have hf : S.w341588 T (D.w224517 β) = S.w224517 (S.w341588 T β) := (D.spec β).trans (w089558 hj)
      rw [if_neg hj, hf, w521620 β hj]
      rfl

end w439130.w902588.w281130
