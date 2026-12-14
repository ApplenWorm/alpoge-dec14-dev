module
public import P.M17649

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w333723

def w528174 (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => w055375 v b = w055375 v' b
def v542655 {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', w528174 ch v v' → d v e = d v' e

structure w911996 (St E w227138 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → w227138 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace w911996
variable {St w598796 E w227138 Y w865836 w688233 ι : Type} [Fintype E] [Fintype w865836] [Fintype w227138] (S : w911996 St E w227138 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : w654877 :=
  ∑ d : Fin 4 → E → F, v777704 (v542655 (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def w123946 (Q : w227138 → ℕ → Prop) (st : w865836 → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def v333374 [Fintype St] (i : ℕ) (Q : w227138 → ℕ → Prop) (x : w865836 → Fin 4 → Y → F) : w654877 :=
  ∑ st : w865836 → St, v777704 (S.w123946 Q st) * ∏ b, S.term i (st b) (x b)
def w142773 (st : w865836 → St) (ch : Option Bool) (p : w865836 × E) : F := S.mask (st p.1) ch p.2
def v042171 (i : ℕ) (v : Fin 4) (st : w865836 → St) (x : w865836 → Y → F) (d : w865836 × E → F) : w654877 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma w852636 (st : w865836 → St) (ch) : wt (S.w142773 st ch) = ∑ b, wt (S.mask (st b) ch) := by
  simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rfl

lemma w137522 (i : ℕ) (st : w865836 → St) (x : w865836 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → w865836 × E → F, v777704 (v542655 (S.w142773 st) d) * ∏ v, S.v042171 i v st (x · v) (d v) := by
  let eqv : (w865836 → Fin 4 → E → F) ≃ (Fin 4 → w865836 × E → F) :=
    { toFun := fun D v p => D p.1 v p.2, invFun := fun d b v e => d v (b, e),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  simp only [term]
  rw [← w763400 (X := fun _ : w865836 => Fin 4 → E → F)
    (fun b d => v777704 (v542655 (S.mask (st b)) d) * ∏ v, mono i (S.τ v (st b) (x b v) (d v)))]
  refine Fintype.sum_equiv eqv _ _ fun D => ?_
  rw [prod_mul_distrib, w781523, Finset.prod_comm]
  congr 1
  exact w279204 ⟨fun h ch p hm v v' hl => h p.1 ch p.2 hm v v' hl, fun h b ch e hm v v' hl => h ch (b, e) hm v v' hl⟩

def v775217 (enc : St → w598796) (dec : w598796 → St) : w911996 w598796 E w227138 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

private lemma w620486 {enc : St → w598796} {dec : w598796 → St} (i : ℕ) (c : w598796) (x : Fin 4 → Y → F) :
    (S.v775217 enc dec).term i c x = if enc (dec c) = c then S.term i (dec c) x else 0 := by
  unfold term v775217
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte, w701050, Fin.prod_univ_four, mul_zero, Finset.sum_const_zero]

lemma w731220 [Fintype St] [Fintype w598796] {enc : St → w598796} {dec : w598796 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : w865836 → Fin 4 → Y → F) : (S.v775217 enc dec).v333374 i Q x = S.v333374 i Q x := by
  have hinj : Function.Injective fun st : w865836 → St => enc ∘ st := fun a b e =>
    funext fun b' => by simpa [h] using congrArg (fun f => dec (f b')) e
  refine (Fintype.sum_of_injective _ hinj _ _ (fun st' hst => ?_) fun st => ?_).symm
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (st' b)) ≠ st' b := by
      by_contra hc
      exact hst ⟨dec ∘ st', funext fun b => not_not.1 fun hb => hc ⟨b, hb⟩⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp only [w620486, hb, ↓reduceIte]), mul_zero]
  · simp only [w620486]
    simp only [w123946, v775217, Function.comp_apply, h, ↓reduceIte]

def w683657 (S : w911996 (w688233 → F) E w227138 Y) (v : Fin 4) (y : w688233 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure w131981 (S : w911996 (w688233 → F) E w227138 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, w331486 V i (v076777 fun c => S.mask c ch)
  flag : w331486 V i (v076777 S.flag)
  τ : ∀ v, w331486 V i (S.w683657 v)

lemma w448773 [Fintype w688233] [Fintype Y] (S : w911996 (w688233 → F) E w227138 Y) {a R : ℕ} (h1 : card w688233 + card w227138 ≤ a)
    (h2 : card w688233 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.v753664 i φ → S.w131981 V i := by
  let T : Option Bool ⊕ Unit ⊕ Fin 4 → w228079 :=
    Sum.elim (fun ch => { κ := w688233 ⊕ E, ψ := v076777 fun c => S.mask c ch })
      (Sum.elim (fun _ => { κ := w688233 ⊕ w227138, ψ := v076777 S.flag }) fun v => { κ := w688233 ⊕ Y ⊕ E, ψ := S.w683657 v })
  have ha : ∀ m, card (T m).κ ≤ a := by
    rintro (ch | _ | v)
    · show card (w688233 ⊕ E) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (w688233 ⊕ w227138) ≤ a
      rw [Fintype.card_sum]
      omega
    · show card (w688233 ⊕ Y ⊕ E) ≤ a
      simp only [Fintype.card_sum]
      omega
  have hR' : ∀ m y, |((T m).ψ y).2| ≤ R := by
    rintro (ch | _ | v) y
    · have h0 : ((T (.inl ch)).ψ y).2 = 0 := w346093 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · have h0 : ((T (.inr (.inl ()))).ψ y).2 = 0 := w346093 _ y
      rw [h0, abs_zero]
      exact Nat.cast_nonneg R
    · exact hR _ _ _ _
  obtain ⟨φ, hφ, hc⟩ := w333696 (by simp) T ha hR'
  exact ⟨φ, hφ, fun V i hV => ⟨fun ch => hc V i hV (.inl ch), hc V i hV (.inr (.inl ())), fun v => hc V i hV (.inr (.inr v))⟩⟩

section w290404
variable [V : Val] {S : w911996 (w688233 → F) E w227138 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → w865836 → w688233 → F}

lemma w199947 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) (Q : w227138 → ℕ → Prop) :
    w516496 (5000 * (card w227138 + 1) * (card w865836 + 1)) fun x => v777704 (S.w123946 Q (cd x)) := by
  refine w550935 (w987486 (w678261 (s := card w227138 * (4000 * (card w865836 + 1))) hS.flag hc
    (w624417 fun k => w000793 (a := fun z b => z (.inr (b, k))) (fun b => w843220.v910903 _) (Q k))) fun x => rfl) ?_
  simp only [Fintype.card_prod]
  nlinarith

lemma w936706 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) (v : Fin 4) {y : (ι → F) → w865836 → Y → F}
    (hy : ∀ b k, w843220 (y · b k)) {d : (ι → F) → w865836 × E → F} (hd : ∀ p, w843220 (d · p)) :
    w516496 (card w865836) fun x => S.v042171 i v (cd x) (y x) (d x) := by
  refine w550935 (w987486 (w613196 fun b => hS.τ v _
    (g := fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> first | exact hc b k | exact hy b k | exact hd (b, k)))
    fun x => rfl) (by simp)

lemma w356442 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) {d : (ι → F) → Fin 4 → w865836 × E → F}
    (hd : ∀ v p, w843220 (d · v p)) : w516496 (3 * card w865836 + 51 * card (w865836 × E)) fun x => v777704 (v542655 (S.w142773 (cd x)) (d x)) := by
  have H : ∀ ch : Option Bool, w516496 (card (w865836 × E) + (card w865836 + card (w865836 × E) * (4 * (4 * 1)))) fun x =>
      v777704 (∀ (p : w865836 × E) (v v' : Fin 4), S.mask (cd x p.1) ch p.2 = 1 → w528174 ch v v' → d x v p = d x v' p) :=
    fun ch => w678261 (hS.mask ch) hc (w624417 fun p => w624417 fun v => w624417 fun v' =>
      w722664 (w843220.v910903 (Sum.inr p)) ((hd v p).w876644 Sum.inl) ((hd v' p).w876644 Sum.inl)
        fun a b c => a = 1 → w528174 ch v v' → b = c)
  refine w550935 (w987486 (w624417 H) fun x => w279204 ?_) ?_
  · exact ⟨fun h ch p v v' hm hl => h ch p hm v v' hl, fun h ch p hm v v' hl => h ch p v v' hm hl⟩
  · simp only [Fintype.card_option, Fintype.card_bool]
    omega

lemma w223075 [Fintype w688233] (hS : S.w131981 V i) (Q : w227138 → ℕ → Prop) {y : (ι → F) → w865836 → Fin 4 → Y → F}
    (hy : ∀ b v k, w843220 (y · b v k)) : w516496 (card (w865836 × w688233) + 5000 * (card w227138 + 2) * (card w865836 + 1) + 55 * card (w865836 × E))
      fun x => S.v333374 i Q (y x) := by
  have inner := (w356442 hS (cd := fun (z : (ι ⊕ w865836 × w688233) ⊕ Fin 4 × w865836 × E → F) b k => z (.inl (.inr (b, k))))
    (fun b k => w843220.v910903 _) (d := fun z v p => z (.inr (v, p))) fun v p => w843220.v910903 _).mul
    (w613196 fun v => w936706 hS (fun b k => w843220.v910903 (Sum.inl (Sum.inr (b, k)))) v
      (y := fun z b k => y (fun j => z (.inl (.inl j))) b v k) (fun b k => (hy b v k).w876644 _)
      (d := fun z p => z (.inr (v, p))) fun p => w843220.v910903 _)
  have top := w481191 ((w199947 hS (cd := fun (z : ι ⊕ w865836 × w688233 → F) b k => z (.inr (b, k))) (fun b k => w843220.v910903 _) Q).mul
    (w481191 inner))
  refine w550935 (w987486 top fun x => ?_) ?_
  · simp only [v333374, w137522]
    refine (Fintype.sum_equiv (Equiv.curry w865836 w688233 F) _ _ fun u => ?_).symm
    congr 1
    exact Fintype.sum_equiv (Equiv.curry (Fin 4) (w865836 × E) F) _ _ fun u => rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
end w290404
end w911996
end w333723
end
end w357961.v810778
