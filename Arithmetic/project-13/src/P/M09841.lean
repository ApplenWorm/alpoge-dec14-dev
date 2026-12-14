import P.M63128
import P.M04382
import P.M04245
import P.M01848
import P.M60458

section

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w843187

variable {p : ℕ} [Fact p.Prime]

theorem w161759 {M M' : w322504.{0} (w702044 p)} {Λ : w904492.w143928 (w702044 p)} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : w322504.w289513 φ)
    (c : w904492.w628217 Λ M) : (c.hom φ (hφ Unit)).v593690 ≤ c.v593690 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [w904492.w628217.hom, w560912.w040377]
    exact w904492.w775528.w642733 _ _ _

theorem w264557 (k : ℕ) (u : w702044 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) =
        WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul,
          ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
          WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem w209022 (k : ℕ) (t : w702044 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (w945090 k t)) =
        WittVector.teichmuller p t := by
  rw [w264557, w945090, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem w666648 (lim : w521680) {M : w322504.{0} (w702044 p)} {x y : M.F}
    (h : w775657 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall
      fun _ => by simpa using w623087.v419109 x le_rfl⟩ h

end w439130.w906888.w565755.w569116.w843187

namespace w439130.w906888.w565755.w569116
open w843187 w292320 w235018 w639570

open Classical in
theorem w234117 : w843187 := by
  intro lim w059429 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ w512847
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (w701434 Z α γ)
      (w590648 w512847 hαγ)
  set X := b.X ()
  have hX : w560354 X := w059429 p _ _ _ X hp
  have w718892 : ((X.w284285 0).map (b.w553964 ())).up = w169362 (b.w553964 ()) (X.ζ (v657442 (v663444 0))) := by
    simp [w816164.map, w248723.w744189, w560388.v642264]
  have fibre : ∀ t : w702044 p, w169362 (b.w553964 ()) (w912045.v004607 X 0 1 (t : OnePoint (w702044 p))) =
      ξ Z (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j) := by
    intro t
    rw [w334709 fr w512847 hαγ, ← w662368 b fr w512847]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : w169362 (b.w553964 ()) (X.ζ (v657442 (v663444 0))) =
          ξ (w701434 Z α γ) (w442346 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine w666648 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed
                           (map_zero _) _)
        rwa [w841286, map_one, one_smul, w718892] at this
      rw [w660138, w169362, w322504.w127528, ← w169362, ← w169362, h0]
    · obtain ⟨c₁, hc₁⟩ := w539500 X hp hX (Units.mk0 t ht)
      refine (w666648 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (w209022 (D + j) t)).symm.box (w623087.v419109 (w169362 (b.w553964 ())
        ((b.X ()).ζ (v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • v663444 1)))) le_rfl)
      have e₁ := (w088271 (b.w553964 ())).2 h₁
      rw [w169362, w322504.w127528, ← w169362, ← w169362, w338355, ← w718892] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have w832098 : w470101 α γ (WittVector.teichmuller p (0 : w702044 p)) (1 : Matrix A A (v608917 p)) = 1 := by
    ext x l
    simp [w470101, w771942, WittVector.teichmuller_zero]
  have w348061 : w169362 (b.w553964 ()) (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) =
      ξ Z 1 (w646265 α γ j) := by
    rw [fibre, w832098]
  have w232419 : w225675 (w235018.w482450 X) = w225675 (ξ Z 1 (w646265 α γ j)) := by
    rw [← w348061, w169362, w134785, ← w235018.w406790, w904492.w628217.w528274]
  have w804380 : ∀ x y : (b.Ω ()).F, w530770 x y = w530770 (w169362 (b.w553964 ()) x) (w169362 (b.w553964 ()) y) := fun x y =>
    (w322504.w948989 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := w011121 (j := j) fr w512847 hαγ
  have hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ := by
    have w224517 : w530770 (w912045.v004607 X 0 1 ∞) (X.w110838 0).up + w530770 (w912045.v004607 X 0 1 ∞)
        (X.w110838 0).w807418 ≤ 0 := by
      have := w828581 (w912045.v004607 X 0 1 ∞) (X.w110838 0).up (X.w110838 0).w807418
      rwa [(X.w110838 0).w224517, w087532] at this
    rw [w044525 (X.w110838 0).w807418, w804380, w248723.w778701, w126339 b fr w512847, w348061, g₁]
    rw [w044525, w804380 (X.w110838 0).up, w248723.w778701, w126339 b fr w512847, w175757, w735376 b fr w512847,
        g₂] at w224517
    rw [w175757]
    linarith
  have hgen : ∃ a c : w702044 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ w225675 (w235018.w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p))
          (w912045.v004607 X 0 1 (c : w702044 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w702044 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (w702044 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [w804380, fibre, fibre, w347626 fr w512847 hαγ (Ne.symm hc.2.2), w232419, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := w235018.w542394 X (w175757 X) hsum hgen
  have w105040 := w161759 (b.φ ()) (b.w553964 ()) (w235018.w482450 X)
  refine ⟨(w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit), ne_top_of_le_ne_top fin w105040, ?_, ∅,
      Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [w272623 hαγ]
    exact (ENNReal.toReal_mono fin w105040).trans dg
  · have hf : ((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v892529 (t : OnePoint (w702044 p)) =
        ξ Z (w470101 α γ t' 1) (w646265 α γ j) := by
      rw [w904492.w628217.w884748, w235018.w406790, ← w169362, fibre,
          w631988 fr w512847 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : w225675 (w235018.w482450 X) ^ 2 ≤
        ((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v748064 t
            (((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v892529 t) := by
      rw [w904492.w628217.w884748, w904492.w628217.w199524]
      exact con t
    rw [hf, w232419] at key
    exact key

end w439130.w906888.w565755.w569116

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w474559

variable {n : ℕ} {σ B : Type}

theorem w646664 (a : Fin n → ℝ≥0) (i : Fin n) : w499190 a i = a i + w499190 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have w573381 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [w499190, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem w683471 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : w499190 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def w301903 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  w499190 (fun j => a (top β, j)) l - w499190 (fun j => a (bot β, j)) l

def w470268 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem w370095 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : w470268 top bot a (top β, i) = w301903 top bot a β i := by
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [w646265]
  · rintro ⟨β', j⟩ _ w713276
    simp only [w646265]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact w713276 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w572747 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : w470268 top bot a (bot β, i) = w301903 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have w220495 : ∀ x : B × Fin n, w301903 top bot a x.1 x.2 * w646265 (top x.1) (bot x.1) x.2
      (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then w301903 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [w646265]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [w220495]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ w713276
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact w713276 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, w301903, w683471 _ (by omega), w683471 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem w779221 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : w470268 top bot a (r, i) = 0 := by
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [w646265]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem w250139 {x y : Fin n → ℝ≥0} (hI : w004246 x y) (i : Fin n) :
    w499190 x i - w499190 y i ≤ x i ∧ x i - (w499190 x i - w499190 y i) = w499190 y i - w499190 x ((i : ℕ) + 1) ∧
    w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1)) = w499190 y i - w499190 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨w860464, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := w646664 x i
  have hy := w646664 y i
  have r1 : ((w499190 x i - w499190 y i : ℝ≥0) : ℝ) = w499190 x i - w499190 y i := NNReal.coe_sub h1
  have r2 : ((w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) =
      w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) :=
    NNReal.coe_sub w860464
  have w080042 : ((w499190 y i - w499190 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = w499190 y i - w499190 x ((i : ℕ) + 1) :=
      NNReal.coe_sub h3
  have hx' : (w499190 x i : ℝ) = x i + w499190 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (w499190 y i : ℝ) = y i + w499190 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have w977972 : (w499190 x ((i : ℕ) + 1) : ℝ) ≤ w499190 y i := NNReal.coe_le_coe.mpr h3
  have w291770 : (w499190 y ((i : ℕ) + 1) : ℝ) ≤ w499190 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr w860464
  have l1 : w499190 x i - w499190 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have w166225 : w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, w166225, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, w080042]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub w166225, r2, w080042]; linarith

theorem w020362 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, w004246 (fun i => a (top β, i)) fun i => a (bot β, i)) : w470268 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [w370095 top bot hinj]
      exact (w250139 (hI β) i).1
    · rw [w572747 top bot hinj]
      exact (w250139 (hI β) i).2.2.1
  · push Not at h
    rw [w779221 top bot a r h]
    simp

theorem w372789 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot))
    (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, w004246 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - w470268 top bot a) (top β, i) = (a - w470268 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, w370095 top bot hinj, w572747 top bot hinj]
  exact (w250139 (hI β) i).2.1.trans (w250139 (hI β) i).2.2.2.symm

end w474559

open w474559

theorem w956245 : w474559 := by
  intro w714339 w102697 w460165 w663608 w290829 w047115 w851231 w480175 w188591 p _ _ W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285 w712313
  refine w714339 p W n ξ κ ζ w736285 (w102697 p W n ξ κ ζ w736285 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have w313712 : ∀ x : B × Fin n, ∃ c, w253808 ξ κ Z w top bot N s a
      (w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have w713276 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := w851231 w188591 p W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285
      (w047115 w188591 w480175 p W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285 w712313) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : w080701.w702044 p))
          (Finset.univ.image fun v => ((N v : v608917 p).coeff 0 : w080701.w702044 p)))
      w713276 hU hF
    exact ⟨_, w290829 p W n ξ κ ζ w736285 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using w313712
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, w253808 ξ κ Z w top bot N s a
      (∑ x ∈ S, w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2 +
          (a - w470268 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, w663608 p W n ξ κ ζ w736285 Z w top bot k N s a _ hU hF hinj
          (w372789 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, w460165 p W n ξ κ ζ w736285 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← w470268, add_tsub_cancel_of_le (w020362 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w105103

variable {p : ℕ} [Fact p.Prime] [NeZero p]

omit [NeZero p] in
theorem w449766 {A : Type} (t : v608917 p) {w : Matrix Bool A (v608917 p)} (hw : w012146 w) :
    w012146 (w019550 t w) := by
  unfold w012146 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ α l, (w019550 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
    intro α l
    cases α <;> simp [w019550, w771942, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
  have w333840 := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have hl := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, row] at hl ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hl ⊢
    linear_combination hl)
  intro α
  have h0 := w333840 false
  have h1 := w333840 true
  cases α
  · simpa using h0
  · simp only [↓reduceIte] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    rw [h0, zero_mul, add_zero] at h1
    exact h1

theorem w473360 {n : ℕ} (j : Fin n) (l : ℕ) :
    w499190 (fun i => w685963 j (false, i)) l = if l ≤ (j : ℕ) then 1 else 0 := by
  unfold w499190 w685963
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

theorem w386099 {n : ℕ} (j : Fin n) (l : ℕ) :
    w499190 (fun i => w685963 j (true, i)) l = if l + 1 ≤ (j : ℕ) then 1 else 0 := by
  unfold w499190 w685963
  simp only [↓reduceIte]
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
    simp [hj]
  · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
    · simp only [show (i₀ : ℕ) = (j : ℕ) - 1 from rfl]
      split_ifs <;> first | rfl | omega
    · have w713276 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
      simp [w713276]

theorem w393067 {n : ℕ} (j : Fin n) :
    w004246 (fun i => w685963 j (false, i)) fun i => w685963 j (true, i) := by
  intro l
  rw [w473360, w473360, w386099]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp

theorem w667023 {n : ℕ} (j : Fin n) (κ : ℝ) :
    w075803.v296260 n κ (fun i => w685963 j (false, i)) - w075803.v296260 n κ
        (fun i => w685963 j (true, i)) = κ := by
  have hX : w075803.v296260 n κ (fun i => w685963 j (false, i)) = ((j : ℕ) + 1) * κ := by
    unfold w075803.v296260 w685963
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  have hY : w075803.v296260 n κ (fun i => w685963 j (true, i)) = (j : ℕ) * κ := by
    unfold w075803.v296260 w685963
    simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · rw [Finset.sum_eq_zero (fun i _ => by simp [hj])]
      simp [hj]
    · let i₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single i₀ (fun i _ hi => ?_) (by simp)]
      · have e : (i₀ : ℕ) + 1 = j := by simp only [i₀]; omega
        simp only [e, ↓reduceIte, NNReal.coe_one, one_mul]
        rw [← e]; push_cast; ring
      · have w713276 : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp only [i₀]; omega))
        simp [w713276]
  rw [hX, hY]; ring

theorem w434263 {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
    {ξ : w672285 W n} {κ : ℝ}
    (hR : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n))
    {w w' : Matrix Bool A (v608917 p)} (j : Fin n) (w512847 : w369767 (fun ω α => Z α ω)) (hw : w012146 w)
    (hw' : w012146 w') :
    w225675 (ξ Z w (w685963 j)) = w225675 (ξ Z w' (w685963 j)) := by
  have h := hR.gram Z w (w685963 j) (w685963 j) w512847 hw
  have h' := hR.gram Z w' (w685963 j) (w685963 j) w512847 hw'
  rw [w539883.w206583] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (w539883.w603083 _) (w539883.w603083 _) two_ne_zero).1 h

theorem w457648 {X : Type*} [MetricSpace X] [w903466 X] {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * w225675 x := by
  have h := w903466.w373261 c 1 x
  rw [one_smul] at h
  rw [h, w903466.w225675, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end w105103

open w105103 in
theorem w171303 : w105103 := by
  intro p _ _ W n ζ ξ κ hR hC A _ _ Z w j k N c s w512847 hw hN hs hc
  have inj : Function.Injective (Sum.elim (fun _ : Unit => false) fun _ : Unit => true) := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all
  have law := hC Z w (w685963 j) (fun _ : Unit => false) (fun _ => true) k N
    (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) s w512847 hw inj
    (fun _ => w393067 j) hN hs
  have w297015 : ∀ t : v608917 p, w225675 (ξ Z (w019550 t w) (w685963 j)) =
      w225675 (ξ Z w (w685963 j)) :=
    fun t => w434263 hR Z j w512847 (w449766 t hw) hw
  refine le_trans (le_of_eq ?_) law
  simp only [Fintype.sum_unique, w667023]
  change _ = ∑ v, w225675 (ξ Z w (w685963 j)) * (w225675 (ξ Z w (w685963 j)) -
    dist (c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j))
        (ξ Z (w019550 (N v : v608917 p) w) (w685963 j))) - κ
  simp only [w457648 (hc _), w297015, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w439130.w906888.w565755.w569116

end

end
