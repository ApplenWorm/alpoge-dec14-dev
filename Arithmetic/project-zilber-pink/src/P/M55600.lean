module

public import P.M65225

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066.w943200
open Flat (w844658)
variable {H : w501933} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat)
  {h s G R : ℝ}

def w159855 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem w853826 (R G : ℝ) : 0 < w159855 R G := Real.exp_pos _

theorem w613391 {Q : Type} [Fintype Q] (q : Q → v297605) (hG : 0 < G) (hh : 0 ≤ h)
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((w844658 (Sum.elim (fun v : w438876 H.L => H.v485645 h s v) q) -
      w844658 fun v : w438876 H.L => H.v485645 h s v) * Real.log (Fintype.card Bool) / G) ≤
      w159855 R G := by
  have hV := w454010 (Sum.elim (fun v : w438876 H.L => H.v485645 h s v) q) hh hR (by
    rintro (⟨v, w573381⟩ | p)
    · simp only [w438876, mem_insert, mem_singleton] at w573381
      rcases w573381 with rfl | rfl
      · exact .inl (by simpa [w501933.v485645] using hR)
      · exact .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩
    · exact (hq p).imp id fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩)
  have := H.w897484 hh s
  rw [w159855, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def w288067 (P : w943200 H K') (Z : w943200 H K) (h s : ℝ) : w930260 :=
  ((w386586 H K ⊞ Z).w895386 h s).w998683 .o fun x => (v236714 P h (w501155 (w386586 H K) Z h s .o x)).w830936 F

theorem w052263 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) : ∀ m, (v236714 P h m).T ≠ 0
  | false => w485660
  | true => hP

private theorem w803306 (a : w930260) : 0 ≤ w930260.ex F G a := by
  unfold w930260.ex; split_ifs <;> positivity

theorem w831579 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) (Z : w943200 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (P.w263080 K ⊞ Z).ex F h s G ≤ (w288067 F P Z h s).ex F G * w159855 R G := by
  have h1 : ((P.w263080 K ⊞ Z).w895386 h s).w671985 (w851062 P Z h s) := w930260.w946311 _ _ _ _
  refine ((h1.trans (w764228 P Z h s).1).w222813 F hG).trans ?_
  refine (w930260.w318017 F _ _ _ (w433274 (w386586 H K) Z h s) (v₀ := .o) (by simp [w438876])
    (v236714 P h) (w052263 hP) hG).trans (mul_le_mul_of_nonneg_left ?_ (w803306 F _))
  refine w613391 _ hG hh hR ?_
  rintro ⟨_ | _, v⟩
  · exact Empty.elim v
  · cases v with
    | o => exact .inl (by simpa [v236714, w501933.v485645] using hR)
    | w759487 l => exact .inl (hd l)
    | _ => exact .inr rfl

theorem w798701 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) (Z : w943200 H K) (hG : 0 < G)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    (w288067 F P Z h s).ex F G ≤ (P.w263080 K ⊞ Z).ex F h s G * w159855 R G := by
  refine (w930260.w262780 F ((w386586 H K ⊞ Z).w895386 h s) .o (w501155 (w386586 H K) Z h s .o) (v236714 P h)
    (w052263 hP) hG).trans (((w764228 P Z h s).2.w222813 F hG).trans ?_)
  exact (w930260.w378895 F _ _ _ (w433274 (P.w263080 K) Z h s) (v₀ := .o) (by simp [w438876]) H.d
    hG).trans (mul_le_mul_of_nonneg_left (w613391 _ hG hh hR fun l => .inl (hd l))
      (w803306 F _))

theorem w464846 {P : w943200 H K'} {P' : w943200 H K''} (w573381 : (P.w895386 h h).w830936 F ≤ (P'.w895386 h h).w830936 F)
    (Z : w943200 H K) : (w288067 F P Z h s).w671985 (w288067 F P' Z h s) := by
  refine w933345 id (fun _ _ _ e => e _ rfl) (fun _ => rfl) fun x _ => ?_
  have key : ∀ b, (v236714 P h b).w830936 F ≤ (v236714 P' h b).w830936 F
    | false => le_rfl
    | true => w573381
  simp only [w288067, w930260.v764731, w930260.w998683, w930260.w511638, id]
  refine add_le_add (sum_le_sum fun v _ => add_le_add le_rfl ?_) le_rfl
  split_ifs
  exacts [key _, le_rfl]

theorem w005248 {P : w943200 H K'} {P' : w943200 H K''} (hP : (P.w895386 h h).T ≠ 0)
    (w573381 : P.ex F h h h ≤ P'.ex F h h h) (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : Le F h s G (w159855 R G ^ 2) (P.w263080 K) (P'.w263080 K) := by
  have hP' : (P'.w895386 h h).T ≠ 0 := fun e =>
    lt_irrefl 0 (((w930260.w522070 F h hP).trans_le w573381).trans_eq (ite_eq_left e : w930260.ex F h _ = 0))
  have hrv : (P.w895386 h h).w830936 F ≤ (P'.w895386 h h).w830936 F := by
    rw [w943200.ex, w943200.ex] at w573381
    simpa [w930260.ex, hP, hP', div_le_div_iff_of_pos_right hh] using w573381
  intro Z
  calc _ ≤ _ := w831579 F hP Z hG hh.le hR hd
    _ ≤ _ := mul_le_mul_of_nonneg_right (((w464846 F hrv Z).w222813 F hG).trans
      (w798701 F hP' Z hG hh.le hR hd)) (w853826 R G).le
    _ = _ := by ring

end w357961.v174784.w142066.w943200
