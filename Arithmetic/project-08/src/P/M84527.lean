module

public import P.M42797
public import P.M53265
import P.M15542
import P.M03889
import P.M76101

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w122755

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : w911996 w656522 ρ κ) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) (L : ℝ)

def w023798 : w930260 where
  V := w992292 E
  X _ := w152394 ρ κ I j
  T := w158275 s I E j
  y := w420562 E j L
  wt := w219733 s I E j
  w579066 := -(L * w156585 I j)

def w696592 (E : κ → Finset ℝ) : w930260 :=
  w482381 L (fun _ : ρ => v879065.v425603 (w731238 I j)) (fun i => (w936871 I j (s.x i) (E i)).up (s.β i)) (s.v.map (↑))

private theorem w546715 : v185676 (w023798 s I E j L) (fun p : ρ × κ × w731238 I j =>
    w315550 s I E j p.1 p.2.1 p.2.2) fun p => (s.v p.1 p.2.1 : ℚ) := fun z => by
  simp only [w023798, w158275, Fintype.sum_prod_type, w184558]

private theorem w498691 (r i ω) :
    (w023798 s I E j L).v764731 (w315550 s I E j r i ω) = s.β i - w514920 (s.x i) I j - L * w156585 I j := by
  refine congrArg (· + -(L * w156585 I j)) (Fintype.sum_eq_single (α := w992292 E) (.inl false) ?_)
  rintro ((_ | _) | e) h
  exacts [absurd rfl h, rfl, rfl]

private def w379878 (p : ρ × κ × w731238 I j) : ∀ v, (w696592 s I j L fun _ => E).X v :=
  Sum.rec (v879065.v602423 (fun _ : ρ => v879065.v425603 (w731238 I j)) p.1 fun _ => p.2.2)
    (v879065.v602423 (fun i => (w936871 I j (s.x i) E).up (s.β i)) p.2.1 (Option.rec p.2.2 fun e => p.2.2.w501155 (s.x p.2.1 e)))

variable {s I E j L} in
private theorem w729351 (r i ω) : w379878 s I E j L (r, i, ω) (.inl (some ⟨r, ()⟩)) = some ω :=
  v879065.w711972 (a := fun _ : ρ => v879065.v425603 (w731238 I j)) (fun _ => ω) ()

variable {s I E j L} in
private theorem w146339 (r i ω) : w379878 s I E j L (r, i, ω) (.inr (some ⟨i, none⟩)) = some ω :=
  v879065.w711972 (a := fun i => (w936871 I j (s.x i) E).up (s.β i)) _ none

variable {s I E j L} in
private theorem w070379 (r i ω) (e : E) :
    w379878 s I E j L (r, i, ω) (.inr (some ⟨i, some e⟩)) = some (ω.w501155 (s.x i e)) :=
  v879065.w711972 (a := fun i => (w936871 I j (s.x i) E).up (s.β i)) _ (some e)

variable {s I E j L} in
private theorem w110130 (r ω) {i c} (h : c ≠ i) (l) :
    w379878 s I E j L (r, i, ω) (.inr (some ⟨c, l⟩)) = none :=
  v879065.w848586 (a := fun i => (w936871 I j (s.x i) E).up (s.β i)) _ h l

private theorem w720035 {A : Type} {e : v879065 A} {ψ} (h : w765066.w725573 e ψ) (ω x) : e.T ω x = w344779 (x = ψ ω) := by
  by_cases hx : x = ψ ω
  · rw [w784055 hx, hx, h.one]
  · rw [w656982 hx, h.zero ω x hx]

private theorem w237492 :
    v185676 (w696592 s I j L fun _ => E) (w379878 s I E j L) fun p => (s.v p.1 p.2.1 : ℚ) :=
  w680871 L (fun _ => w720035 (w765066.w725573.v425603 _))
    (fun i => w720035 ((w765066.w451212 I j (s.x i) E).up (s.β i))) _

private theorem w634683 (p) : (w696592 s I j L fun _ => E).v764731 (w379878 s I E j L p) =
    s.β p.2.1 - w514920 (s.x p.2.1) I j - L * w156585 I j := by
  refine (w989193 ..).trans (congrArg (· - L * w156585 I j) ?_)
  refine (congrArg₂ (· + ·) (v879065.w230208 _) (v879065.w230208 _)).trans ?_
  simp [v879065.v764731, v879065.v425603, v879065.up, w936871, sub_eq_neg_add]

private theorem w366416 : (w696592 s I j L fun _ => E).w671985 (w023798 s I E j L) := by
  refine (w237492 s I E j L).w373349 (w546715 s I E j L) ?_ fun p =>
    ((w634683 ..).trans (w498691 ..).symm).le
  rintro v ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  rcases v with l | l
  · have ht := Prod.mk.inj (h (.inl true) (by rcases l with _ | l <;> exact (zero_add _).symm))
    obtain rfl := Sum.inr.inj ht.1
    obtain rfl := w731238.w899790 ht.2
    rfl
  have source (hl : (w696592 s I j L fun _ => E).y (.inr l) = 0) :
      w379878 s I E j L (r, i, ω) (.inr l) = w379878 s I E j L (r', i', ω') (.inr l) := by
    have ho := Prod.mk.inj (h (.inl false) hl.symm)
    obtain rfl := Sum.inl.inj ho.1
    obtain rfl := w731238.w899790 ho.2
    rfl
  rcases l with _ | ⟨c, _ | e⟩
  · exact source rfl
  · exact source rfl
  · have he := Prod.mk.inj (h (.inr e) rfl)
    obtain rfl : i = i' := Sum.inl.inj he.1
    by_cases hc : c = i
    · subst hc
      exact (w070379 ..).trans ((congrArg some he.2).trans (w070379 ..).symm)
    · exact (w110130 _ _ hc _).trans (w110130 _ _ hc _).symm

private theorem w431702 : (w023798 s I E j L).w671985 ((w696592 s I j L fun _ => E).w426217 (M := κ) (.inr none) id
    fun e : E => !₂[e * v489123 j, 0]) := by
  refine (w546715 s I E j L).w373349 ((w237492 s I E j L).w426217 _ _ _) ?_ fun p =>
    ((w498691 ..).trans ((w930260.w587317 ..).trans (w634683 ..)).symm).le
  rintro ((_ | _) | e) ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  · obtain rfl : i = i' := h (.inl (.inr none)) rfl
    obtain rfl : ω = ω' := Option.some.inj
      ((w146339 ..).symm.trans ((h (.inl (.inr (some ⟨i, none⟩))) rfl).trans (w146339 ..)))
    rfl
  · obtain rfl : r = r' := h (.inl (.inl none)) (zero_add _)
    obtain rfl : ω = ω' := Option.some.inj
      ((w729351 ..).symm.trans ((h (.inl (.inl (some ⟨r, ()⟩))) (zero_add _)).trans (w729351 ..)))
    rfl
  · obtain rfl : i = i' := h (.inr e) rfl
    exact congrArg (Prod.mk (Sum.inl i)) (Option.some.inj
      ((w070379 ..).symm.trans ((h (.inl (.inr (some ⟨i, some e⟩))) rfl).trans (w070379 ..))))

variable {s E L} (F : Flat) (hL : 0 < L)
include hL

theorem w621094 (hE : ∀ i, w947874 (s.x i) E) :
    (w696592 s I j L fun i => w162415 (s.x i)).ex F L ≤ (w023798 s I E j L).ex F L :=
  ((w590455 (fun _ => v879065.w671985.v419109 _) (fun i => (w617222 (w377283 (hE i))).up le_rfl) _).trans
    (w366416 s I E j L)).w222813 F hL

theorem w456582 (hx : ∀ i, (s.x i).v818032) (hE : ∀ e ∈ E, 0 < e) {R : ℝ} (h0 : 0 ≤ R) (hR : ∀ e ∈ E, e * v489123 j ≤ R) :
    (w023798 s I E j L).ex F L ≤ (w696592 s I j L fun i => w162415 (s.x i)).ex F L *
      Real.exp (R * (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
        Real.pi * Real.log (Fintype.card κ)) / L) := by
  choose e w847125 w577130 using fun i => w479292 (I := I) (hx i) (w034672 (hx i)) hE hR
  have h₁ := w930260.w419207 F (M := κ) (w696592 s I j L fun _ => E) (.inr none) id (fun e : E => !₂[e * v489123 j, 0])
    h0 (fun e => (dist_zero_right _).trans_le ((w765066.w382070 _).trans_le
      ((abs_of_pos (mul_pos (hE e e.2) (w765066.w529570 j))).trans_le (hR e e.2)))) hL
  have h₂ := w810831 F (s := L) hL h0 (fun _ : ρ => (v879065.w671985.v419109 (v879065.v425603 (w731238 I j))).w692302 R)
    (fun i => (w847125 i).up (s.β i)) (s.v.map (↑))
  have h₃ := w437336 F (s := L) hL (fun _ : ρ => (v879065.w671985.v419109 (v879065.v425603 (w731238 I j))).w404879)
    (fun i => (w577130 i).up (s.β i)) (s.v.map (↑))
  refine ((w431702 s I E j L).w222813 F hL).trans (h₁.trans ((mul_le_mul_of_nonneg_right
    (h₂.trans (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)) (Real.exp_pos _).le).trans_eq ?_))
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem w234394 (hF : F.w735106) (hx : ∀ i, (s.x i).v818032) :
    (w696592 s I j L fun i => w162415 (s.x i)).ex F L =
      (w482381 1 (fun _ : ρ => (w928243 I j w142571.v665726).up (-0))
        (fun i => (w928243 I j (w745815 (s.x i) (1 / L))).up (1 / L * s.β i)) (s.v.map (↑))).ex F 1 := by
  have ht : 0 < 1 / L := one_div_pos.2 hL
  rw [w696592, ← w616342 F hF ht, one_div_mul_cancel hL.ne']
  simp only [w323304.w528092]
  have w718892 (e : v879065 (w731238 I j)) : e.up (-0) = e := by simp [v879065.up]
  rw [w718892]
  exact w930260.w380113 F 1
    (w590455 (fun _ => (v879065.w967461 _).1.trans w328008.2) (fun i => (w810723 (hx i) ht.le).2.up le_rfl) _)
    (w590455 (fun _ => w328008.1.trans (v879065.w967461 _).2) (fun i => (w810723 (hx i) ht.le).1.up le_rfl) _)

end w357961.v174784.w122755
