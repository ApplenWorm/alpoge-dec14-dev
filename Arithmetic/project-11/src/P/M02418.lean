module

public import P.M55600
public import P.M66197

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w142066.w943200
variable {H : w501933} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem w523109 (A B C : w943200 H K) : (A ⊞ B ⊞ C).v949032 (B ⊞ A ⊞ C) :=
  .w237201 (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : w943200 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (w427422 (Fin n) A ⊞ C) (w427422 (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (v949032.v815015 (A := w427422 (Fin 0) A) (B := w427422 (Fin 0) B) (.w237201 (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ w427422 (Fin n) A ⊞ C) (B ⊞ w427422 (Fin n) B ⊞ C) :=
      (((ih.v083188 A hn hG).w576345 (w523109 _ _ _) hn hG).trans (h₁.v083188 _ hc hG) hn).w576345
        (w523109 _ _ _) hn' hG
    rw [pow_succ]
    refine ((w175812 A _ (finSuccEquiv n).injective).v815015 C).v256655 ?_ hG
    refine ((w042894 A).v815015 C).v256655 ((w568314 _ _ _).v256655 ?_ hG) hG
    refine Le.w576345 ?_ ((w175812 B _ (finSuccEquiv n).symm.injective).v815015 C) hn' hG
    exact (step.w576345 (w892268 _ _ _) hn' hG).w576345 ((w532989 B).v815015 C) hn' hG

variable [Nonempty K] {Y : w943200 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem w817567 (k₀ : K) (hY : (v034729 H K).v949032 Y) (hg : Y.ex F h h h ≤ (Y.v121055 J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (w159855 R G ^ 2) (v034729 H K ⊞ (Y.v121055 J).w263080 K) ((Y.v121055 J ⊞ (v749107 H k₀ g).w263080 K) ⊞ (Y.v121055 J).w263080 K) := by
  have hc : 0 ≤ w159855 R G ^ 2 := sq_nonneg _
  have h0 : (Y.w895386 h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((w820540 F hh hh.le).trans (hY.w222813 F hh)).trans_eq (ite_eq_left e))
  have w573381 : Y.ex F h h h ≤ (Y.v121055 J ⊞ v749107 H k₀ g).ex F h h h :=
    hg.trans (w288256 F k₀ g hh ▸ w210275 F (Y.v121055 J) (v749107 H k₀ g) hh le_rfl)
  have h1 : Le F h s G (w159855 R G ^ 2) (Y.w263080 K) ((v749107 H k₀ g).w263080 K ⊞ (Y.v121055 J).w263080 K) :=
    ((w005248 F h0 w573381 hG hh hR hd).w576345 (w083263 _ _) hc hG).w576345 (w835248 _ _) hc hG
  have h2 := (v254319 Y J hG).trans (h1.v815015 (Y.v121055 J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.v815015 _).v256655 ((h2.w576345 (w835248 _ _) hc hG).w576345 (w892268 _ _ _) hc hG) hG

theorem w767405 (hY : (v034729 H K).v949032 Y) (hg : Y.ex F h h h ≤ (Y.v121055 J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (w159855 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.v121055 J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.v121055 J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have w736210 : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.w558196 hh.le hs hR hd).trans hG
  have key := (w817567 (s := s) k₀ hY hg w736210 hh hR hd).iterate (sq_nonneg _) w736210 (n + 1) ((Y.v121055 J).w263080 K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (w427422 (Fin (n + 1)) (v034729 H K)).ex F h s G := by
    rw [w068177 F _ w736210 hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (w820540 F w736210 (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := w531504 (K := K) F (Y.v121055 J) w736210 hs
  have hp := w531504 (K := K) F (v749107 H k₀ g) w736210 hs
  rw [w288256 F k₀ g w736210] at hp
  have hX := (w591072 F (Y.v121055 J) ((v749107 H k₀ g).w263080 K) w736210 hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← w068177 F _ w736210 hh.le, hcard] at hC
  refine low.trans ((((w448415 _ _).w222813 F w736210).trans ((w448415 _ _).w222813 F w736210)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (w591072 F _ _ w736210 hV).trans ((add_le_add (w591072 F _ _ w736210 hV) le_rfl).trans ?_)
  linarith

end w357961.v174784.w142066.w943200
