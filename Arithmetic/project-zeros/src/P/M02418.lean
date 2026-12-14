module

public import P.M55600
public import P.M66197

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066.w943200
variable {H : w501933} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

private def v714144 {α β γ : Type} : α ⊕ β ⊕ γ → β ⊕ α ⊕ γ
  | .inl a => .inr (.inl a) | .inr (.inl b) => .inl b | .inr (.inr c) => .inr (.inr c)

omit [Fintype K] in
theorem w523109 (A B C : w943200 H K) : (A ⊞ B ⊞ C).v949032 (B ⊞ A ⊞ C) := by
  refine v949032.w237201 v714144 v714144 ?_ ?_ <;> rintro (_ | _ | _) <;> (try rintro (_ | _ | _)) <;>
    first | rfl | exact le_rfl

theorem Le.iterate {A B C : w943200 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c)
    (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (w427422 (Fin n) A ⊞ C) (w427422 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ((v949032.w237201 (A := w427422 (Fin 0) A) (B := w427422 (Fin 0) B) (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0) fun a => a.1.elim0).v815015 C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hm : 0 ≤ c ^ n * c := mul_nonneg hn hc
    have e := finSuccEquiv n
    have L := ((ih.v083188 A hn hG).w576345 (w523109 _ _ _) hn hG).trans
      (h₁.v083188 (w427422 (Fin n) B) hc hG) hn
    rw [pow_succ]
    refine ((w175812 A e e.injective).v815015 C).v256655
      (((w042894 A).v815015 C).v256655 ((w568314 _ _ _).v256655 ?_ hG) hG) hG
    exact (((L.w576345 (w523109 _ _ _) hm hG).w576345 (w892268 _ _ _) hm hG).w576345
      ((w532989 (J := Fin n) B).v815015 C) hm hG).w576345
      ((w175812 B e.symm e.symm.injective).v815015 C) hm hG

variable [Nonempty K] {Y : w943200 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem w817567 (k₀ : K) (hY : (v034729 H K).v949032 Y)
    (hg : Y.ex F h h h ≤ (Y.v121055 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (w159855 R G ^ 2) (v034729 H K ⊞ (Y.v121055 J).w263080 K)
      ((Y.v121055 J ⊞ (v749107 H k₀ g).w263080 K) ⊞ (Y.v121055 J).w263080 K) := by
  have hP : (Y.w895386 h h).T ≠ 0 := fun h0 => by
    obtain ⟨P, Q, hT, -⟩ := hY
    have h1 : ∀ a b, Y.T a b k₀ H.blank = 0 := fun a b =>
      congrFun h0 (w651222.v750602 a b k₀ H.blank)
    simpa [v034729, h1] using hT k₀ () k₀ H.blank
  have w573381 : Y.ex F h h h ≤ (Y.v121055 J ⊞ v749107 H k₀ g).ex F h h h := by
    have := w210275 F (s := h) (Y.v121055 J) (v749107 H k₀ g) hh le_rfl
    rw [w288256 F k₀ g hh] at this
    linarith
  have hp : (0 : ℝ) ≤ 1 * w159855 R G ^ 2 := by positivity
  rw [← one_mul (w159855 R G ^ 2)]
  exact (hY.v815015 _).v256655 ((((((v254319 Y J hG).trans
    ((w005248 F hP w573381 hG hh hR hd).v815015 (Y.v121055 J) (sq_nonneg _)
    hG) zero_le_one).w576345 ((w083263 _ _).v815015 _) hp hG).w576345 (w835248 _ _) hp
    hG).w576345 (w523109 _ _ _) hp hG).w576345 (w835248 _ _) hp hG) hG

theorem w767405 (hY : (v034729 H K).v949032 Y)
    (hg : Y.ex F h h h ≤ (Y.v121055 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G)
    (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (w159855 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.v121055 J).ex F h s G +
          Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.v121055 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have w736210 : 0 < G := by linarith [mul_nonneg Real.pi_pos.le hR]
  have hV := (H.w558196 hh.le hs hR hd).trans hG
  set D := (Y.v121055 J).w263080 K
  have L := (w817567 (s := s) k₀ hY hg w736210 hh hR hd).iterate (sq_nonneg _) w736210 (n + 1) D
  have c0 := w068177 F (v034729 H K) (J := Fin (n + 1)) (s := s) w736210 hh.le
  set cp := w427422 (Fin (n + 1)) (Y.v121055 J ⊞ (v749107 H k₀ g).w263080 K)
  have c1 := w068177 F (Y.v121055 J ⊞ (v749107 H k₀ g).w263080 K) (J := Fin (n + 1)) (s := s) w736210 hh.le
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at c0 c1
  have w727708 := w531504 F (K := K) (v749107 H k₀ g) w736210 hs
  rw [w288256 F k₀ g w736210] at w727708
  have w694113 := mul_le_mul_of_nonneg_left
    ((w591072 F (Y.v121055 J) _ w736210 hV).trans (add_le_add le_rfl w727708))
    (Real.exp_pos (h * Real.log (n + 1) / G)).le
  calc _ ≤ (w427422 (Fin (n + 1)) (v034729 H K)).ex F h s G := by
          rw [c0]
          exact mul_le_mul_of_nonneg_left (w820540 F w736210 (hh.le.trans hs)) (by positivity)
    _ ≤ ((w427422 (Fin (n + 1)) (v034729 H K) ⊞ D) ⊞ D).ex F h s G :=
          ((w448415 _ D).w222813 F w736210).trans ((w448415 _ D).w222813 F w736210)
    _ ≤ _ := L
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [w591072 F (cp ⊞ D) D w736210 hV, w591072 F cp D w736210 hV,
            w531504 F (K := K) (Y.v121055 J) w736210 hs]) (pow_nonneg (sq_nonneg _) _)

end w357961.v174784.w142066.w943200
