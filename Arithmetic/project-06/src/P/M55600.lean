module

public import P.M65225

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066.w943200
open Flat (w844658)
variable {H : w501933} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def w159855 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem w853826 (R G : ℝ) : 0 < w159855 R G := Real.exp_pos _

theorem w613391 {Q : Type} [Fintype Q] (q : Q → v297605) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((w844658 (Sum.elim (fun v : w438876 H.L => H.v485645 h s v) q) - w844658 fun v : w438876 H.L => H.v485645 h s v) *
      Real.log (Fintype.card Bool) / G) ≤ w159855 R G := by
  have h1 : w844658 (Sum.elim (fun v : w438876 H.L => H.v485645 h s v) q) ≤ h + Real.pi * R := by
    refine w454010 _ hh hR ?_
    rintro (⟨v, w573381⟩ | p)
    · simp only [w438876, mem_insert, mem_singleton] at w573381
      rcases w573381 with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.w897484 hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [w159855, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def w288067 (P : w943200 H K') (Z : w943200 H K) (h s : ℝ) : w930260 :=
  ((w386586 H K ⊞ Z).w895386 h s).w998683 .o fun x => (v236714 P h (w501155 (w386586 H K) Z h s .o x)).w830936 F

theorem w052263 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) : ∀ m, (v236714 P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [w485660, hP]

theorem w831579 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) (Z : w943200 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.w263080 K ⊞ Z).ex F h s G ≤ (w288067 F P Z h s).ex F G * w159855 R G := by
  have h1 := ((w930260.w946311 ((P.w263080 K ⊞ Z).w895386 h s) .o (w501155 (P.w263080 K) Z h s .o) H.d).trans
    (w764228 P Z h s).1).w222813 F hG
  have h2 := w930260.w318017 F ((w386586 H K ⊞ Z).w895386 h s) (w438876 H.L) (w501155 (w386586 H K) Z h s) (w433274 _ _ h s) w100075
    (v236714 P h) (w052263 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (w613391 _ hG hh hR ?_) (w930260.w068577 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem w798701 {P : w943200 H K'} (hP : (P.w895386 h h).T ≠ 0) (Z : w943200 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (w288067 F P Z h s).ex F G ≤ (P.w263080 K ⊞ Z).ex F h s G * w159855 R G := by
  have h1 := w930260.w262780 F ((w386586 H K ⊞ Z).w895386 h s) .o (w501155 (w386586 H K) Z h s .o) (v236714 P h) (w052263 hP) hG
  have h2 := w930260.w378895 F ((P.w263080 K ⊞ Z).w895386 h s) (w438876 H.L) (w501155 (P.w263080 K) Z h s) (w433274 _ _ h s) w100075 H.d hG
  exact h1.trans (((w764228 P Z h s).2.w222813 F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (w613391 _ hG hh hR fun l => .inl (hd l)) (w930260.w068577 F _ _))))

theorem w464846 {P : w943200 H K'} {P' : w943200 H K''} (w573381 : (P.w895386 h h).w830936 F ≤ (P'.w895386 h h).w830936 F) (Z : w943200 H K) :
    (w288067 F P Z h s).w671985 (w288067 F P' Z h s) := by
  refine w933345 id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => w515109 ((w386586 H K ⊞ Z).w895386 h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := w651222.w739677 x
  rcases a with a | a
  exacts [w573381, le_rfl]

theorem w005248 {P : w943200 H K'} {P' : w943200 H K''} (hP : (P.w895386 h h).T ≠ 0) (w573381 : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (w159855 R G ^ 2) (P.w263080 K) (P'.w263080 K) := by
  intro Z
  have hP' : (P'.w895386 h h).T ≠ 0 := fun h0 => (w930260.w522070 F h hP).not_ge (w573381.trans_eq (ite_eq_left h0))
  have hv' : (P.w895386 h h).w830936 F ≤ (P'.w895386 h h).w830936 F := by
    rwa [ex, ex, w930260.ex, w930260.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at w573381
  have h1 := w831579 F (s := s) hP Z hG hh.le hR hd
  have h2 := ((w464846 F (s := s) hv' Z).w222813 F hG).trans (w798701 F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (w853826 R G).le).trans_eq ?_)
  ring

end w357961.v174784.w142066.w943200
