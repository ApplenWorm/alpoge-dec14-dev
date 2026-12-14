module
public import P.M12343

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {ι X J : Type} [Fintype X] [Fintype J]

def v585129 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma w606565 (f : X → ℕ) (x : X) : v585129 f x ≤ card X := by
  exact Finset.card_le_univ _

lemma w326903 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : v585129 f x = q x := by
  have key : ∀ y, f y < f x ↔ q y < q x := fun y => by
    simpa using h.lt_iff_lt (a := q y) (b := q x)
  unfold v585129
  simp_rw [key]
  rw [Finset.card_equiv q (t := Finset.Iio (q x)) (by simp), Fin.card_Iio]

lemma w739430 {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := Fintype.equivFinOfCardEq hm
  let g : Fin m → ℕ := fun i => f (e.symm i)
  refine ⟨e.trans (Tuple.sort g).symm, Monotone.strictMono_of_injective ?_ ?_⟩
  · exact Tuple.monotone_sort g
  · exact fun i j hij => (Tuple.sort g).injective (e.symm.injective (hf hij))

lemma w067276 {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (b + 1) * W ≤ a * W := Nat.mul_le_mul_right _ hab
      nlinarith
  · rintro (hab | ⟨rfl, hee⟩)
    · have : (a + 1) * W ≤ b * W := Nat.mul_le_mul_right _ hab
      nlinarith
    · omega

omit [Fintype X] in
lemma w665510 {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := by
  intro x y hxy
  apply he
  have hm : ∀ z, (k z * W + e z) % W = e z := fun z => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hW z)]
  rw [← hm x, ← hm y]
  exact congrArg (· % W) hxy

private lemma w695412 {κ₁ κ₂ : Type} {f : (κ₁ → F) → F} (hf : w843220 f) :
    w843220 fun y : κ₁ ⊕ κ₂ → F => f fun i => y (.inl i) := by
  obtain ⟨i, φ, h⟩ := hf
  exact ⟨.inl i, φ, fun y => h _⟩

private lemma w605358 {κ : Type} (j : κ) : w843220 fun y : κ → F => y j := ⟨j, id, fun _ => rfl⟩

private lemma w102521 {κ : Type} [Nonempty κ] (c : F) : w843220 fun _ : κ → F => c :=
  ⟨Classical.arbitrary κ, fun _ => c, fun _ => rfl⟩

private lemma w235764 {h w n : ℕ} (hn : card X = n + 1) (hX : n + 1 < 2 ^ w) {e : X → ℕ} (he : e.Injective)
    (hw : ∀ z, e z < 2 ^ w) (w219224 : X → Fin h → F) (pp : X → Fin w → F) (L : Fin (n + 1) → Fin h ⊕ Fin w → F)
    (q : X ≃ Fin (n + 1)) (hq : StrictMono fun i => w733006 (w219224 (q.symm i)) * 2 ^ w + e (q.symm i)) :
    ((∀ z, w733006 (pp z) < n + 1) ∧
      (∀ i : Fin n, w733006 (fun a => L i.castSucc (.inl a)) * 2 ^ w + w733006 (fun a => L i.castSucc (.inr a)) <
        w733006 (fun a => L i.succ (.inl a)) * 2 ^ w + w733006 (fun a => L i.succ (.inr a))) ∧
      ∀ j j' : X ⊕ Fin (n + 1), Sum.elim pp (fun i : Fin (n + 1) => w687516 w i) j = Sum.elim pp (fun i : Fin (n + 1) => w687516 w i) j' →
        Sum.elim (fun z => Sum.elim (w219224 z) (w687516 w (e z))) L j =
          Sum.elim (fun z => Sum.elim (w219224 z) (w687516 w (e z))) L j') ↔
    (L = fun i => Sum.elim (w219224 (q.symm i)) (w687516 w (e (q.symm i)))) ∧
      ∀ z, w733006 (pp z) = v585129 (fun z => w733006 (w219224 z) * 2 ^ w + e z) z := by
  have w731994 : ∀ i : Fin (n + 1), w733006 (w687516 w i) = i := fun i => w042790 (by omega)
  have w806057 : ∀ z, w733006 (w687516 w (e z)) = e z := fun z => w042790 (hw z)
  have hpq : ∀ z, v585129 (fun z => w733006 (w219224 z) * 2 ^ w + e z) z = q z := w326903 q hq
  constructor
  · rintro ⟨h1, h2, h3⟩
    let π : X → Fin (n + 1) := fun z => ⟨w733006 (pp z), h1 z⟩
    have w710571 : ∀ z, pp z = w687516 w (π z) := fun z => w323031 (by rw [w731994])
    have hL : ∀ z, L (π z) = Sum.elim (w219224 z) (w687516 w (e z)) := fun z =>
      (h3 (.inl z) (.inr (π z)) (by simpa using w710571 z)).symm
    have hπ : π.Injective := fun z z' w808970 => by
      have := congrArg (fun v => w733006 fun a => v (Sum.inr a)) ((hL z).symm.trans ((congrArg L w808970).trans (hL z')))
      simp only [Sum.elim_inr] at this
      rw [w806057, w806057] at this
      exact he this
    let Q := Equiv.ofBijective π ((Fintype.bijective_iff_injective_and_card π).2 ⟨hπ, by simp [hn]⟩)
    have w394241 : ∀ z, w733006 (fun a => L (π z) (.inl a)) * 2 ^ w + w733006 (fun a => L (π z) (.inr a)) =
        w733006 (w219224 z) * 2 ^ w + e z := fun z => by
      simp only [hL z, Sum.elim_inl, Sum.elim_inr]
      rw [w806057]
    have hQ : StrictMono fun i => w733006 (w219224 (Q.symm i)) * 2 ^ w + e (Q.symm i) := by
      have hm := (Fin.strictMono_iff_lt_succ
        (f := fun i => w733006 (fun a => L i (.inl a)) * 2 ^ w + w733006 (fun a => L i (.inr a)))).2 h2
      have hs : ∀ i, w733006 (w219224 (Q.symm i)) * 2 ^ w + e (Q.symm i) =
          w733006 (fun a => L i (.inl a)) * 2 ^ w + w733006 (fun a => L i (.inr a)) := fun i => by
        rw [← w394241]; exact congrArg (fun i => w733006 (fun a => L i (.inl a)) * 2 ^ w + w733006 (fun a => L i (.inr a)))
          (Q.apply_symm_apply i)
      intro i j hij
      simp only [hs]
      exact hm hij
    have w250957 : ∀ z, π z = q z := fun z => Fin.ext ((w326903 Q hQ z).symm.trans (hpq z))
    refine ⟨funext fun i => ?_, fun z => by rw [hpq]; exact congrArg Fin.val (w250957 z)⟩
    have := hL (q.symm i)
    rwa [w250957, q.apply_symm_apply] at this
  · rintro ⟨rfl, hp⟩
    have hpq' : ∀ z, w733006 (pp z) = q z := fun z => (hp z).trans (hpq z)
    refine ⟨fun z => by rw [hpq']; exact (q z).isLt, fun i => ?_, ?_⟩
    · have := Fin.strictMono_iff_lt_succ.1 hq i
      simpa [w806057] using this
    · rintro (z | i) (z' | i') hj <;> simp only [Sum.elim_inl, Sum.elim_inr] at hj ⊢
      · rw [q.injective (Fin.ext ((hpq' z).symm.trans ((congrArg w733006 hj).trans (hpq' z'))))]
      · rw [← Fin.ext ((hpq' z).symm.trans ((congrArg w733006 hj).trans (w731994 i'))), q.symm_apply_apply]
      · rw [← Fin.ext ((hpq' z').symm.trans ((congrArg w733006 hj).symm.trans (w731994 i))), q.symm_apply_apply]
      · rw [Fin.ext ((w731994 i).symm.trans ((congrArg w733006 hj).trans (w731994 i')))]

lemma w596141 {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, w843220 (k · z i))
    (hp : ∀ z i, w843220 (p · z i)) : w646382 (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      v777704 (∀ z, w733006 (p x z) = v585129 (fun z => w733006 (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with hXe | ⟨⟨z0⟩⟩
  · refine w401149.2 ⟨Empty, Empty, inferInstance, inferInstance, nofun, nofun, by simp, by simp, fun x => ?_⟩
    simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := ⟨card X - 1, by have := Fintype.card_pos_iff.2 ⟨z0⟩; omega⟩
  have hX' : n + 1 < 2 ^ w := hn ▸ hX
  have hw0 : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hX'
  have : Nonempty ι := by obtain ⟨i, -, -⟩ := hp z0 ⟨0, hw0⟩; exact ⟨i⟩
  let B := Fin (n + 1) × (Fin h ⊕ Fin w)
  let w596062 : (ι ⊕ B → F) → ι → F := fun y i => y (.inl i)
  let L : (ι ⊕ B → F) → Fin (n + 1) → Fin h ⊕ Fin w → F := fun y i c => y (.inr (i, c))
  have lp : ∀ z j, w843220 fun y : ι ⊕ B → F => p (w596062 y) z j := fun z j => w695412 (hp z j)
  have w265582 : ∀ z j, w843220 fun y : ι ⊕ B → F => k (w596062 y) z j := fun z j => w695412 (hk z j)
  have lL : ∀ i c, w843220 fun y : ι ⊕ B → F => L y i c := fun i c => w605358 _
  have lc : ∀ c : F, w843220 fun _ : ι ⊕ B → F => c := w102521
  have t1 : w646382 (card X * (5 * w + 1)) fun y => v777704 (∀ z, w733006 (p (w596062 y) z) < n + 1) := by
    refine w624417 fun z => w987486 (w285766.w452360 w (a := fun y => p (w596062 y) z) (b := fun _ => w687516 w (n + 1))
      (ci := fun _ => 0) (co := fun _ => 1) (lp z) (fun _ => lc _) (lc _) (lc _)) fun y => w279204 ?_
    rw [w042790 hX']
    simp
  have t2 : w646382 (n * (5 * (h + w) + 3)) fun y => v777704 (∀ i : Fin n,
      w733006 (fun a => L y i.castSucc (.inl a)) * 2 ^ w + w733006 (fun a => L y i.castSucc (.inr a)) <
        w733006 (fun a => L y i.succ (.inl a)) * 2 ^ w + w733006 (fun a => L y i.succ (.inr a))) := by
    have := w624417 (J := Fin n) fun i => w516496.v729578 (a := fun y a => L y i.castSucc (.inl a))
      (b := fun y a => L y i.succ (.inl a)) (a' := fun y a => L y i.castSucc (.inr a))
      (b' := fun y a => L y i.succ (.inr a)) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _) (fun a => lL _ _)
    rwa [Fintype.card_fin] at this
  have w823203 := w909573 (ι ⊕ B) (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
    (fun y => Sum.elim (p (w596062 y)) fun i : Fin (n + 1) => w687516 w i)
    (fun y => Sum.elim (fun z => Sum.elim (k (w596062 y) z) (w687516 w (e z))) (L y))
    (by simp only [Fintype.card_sum, Fintype.card_fin, hn, pow_succ]; omega)
    (by rintro (z | i) j; exacts [lp z j, lc _])
    (by rintro (z | i) (j | j); exacts [w265582 z j, lc _, lL i _, lL i _])
  have hso : ∀ x : ι → F, ∃ q : X ≃ Fin (n + 1), StrictMono fun i => w733006 (k x (q.symm i)) * 2 ^ w + e (q.symm i) :=
    fun x => w739430 (w665510 (k := fun z => w733006 (k x z)) he hw) hn
  have w654577 := w243959 (w782360 t1 (w782360 t2 w823203))
    (fun x b => Sum.elim (k x ((hso x).choose.symm b.1)) (w687516 w (e ((hso x).choose.symm b.1))) b.2)
    (q := fun x => ∀ z, w733006 (p x z) = v585129 (fun z => w733006 (k x z) * 2 ^ w + e z) z) fun x b => by
      refine (w235764 hn hX' he hw (k x) (p x) (fun i c => b (i, c)) _ (hso x).choose_spec).trans
        (and_congr_left' ⟨fun hb => funext fun ⟨i, c⟩ => congrFun (congrFun hb i) c, ?_⟩)
      rintro rfl
      rfl
  refine w550935 w654577 ?_
  simp only [B, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, hn]
  have h4 : 4 ≤ (w + 2) ^ 2 := by nlinarith
  nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w), Nat.zero_le ((n + 1) * (h + 2 * w + 1))]

lemma w372563 (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, v585129 (fun z => k z.1 * W + e z) x / 2 = v585129 (fun z => k z.1 * W + e z) y / 2 ∧
      v585129 (fun z => k z.1 * W + e z) x % 2 ≠ v585129 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  set key : J × Bool → ℕ := fun z => k z.1 * W + e z with w036682
  obtain ⟨q, hq⟩ := w739430 (w665510 (k := fun z => k z.1) he hW) rfl
  have hP : ∀ x, v585129 key x = q x := w326903 q hq
  have hlt : ∀ x y, key x < key y ↔ q x < q y := fun x y => by
    simpa using hq.lt_iff_lt (a := q x) (b := q y)
  have w371607 : ∀ x y, key x < key y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y :=
    fun x y => w067276 (hW x) (hW y)
  have hqm : ∀ x, (q x : ℕ) < 2 * card J := fun x => by
    have := (q x).isLt; simpa [Fintype.card_prod, mul_comm] using this
  let pt : J × Bool → Fin (card (J × Bool)) := fun x =>
    ⟨if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1, by
      have := hqm x; simp only [Fintype.card_prod, Fintype.card_bool]; split_ifs <;> omega⟩
  let σ := fun x => q.symm (pt x)
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else (q x : ℕ) - 1 := fun x => by
    simp [σ, pt]
  have hnb : ∀ u v, (q v : ℕ) = (q u : ℕ) + 1 → (q u : ℕ) % 2 = 0 → k v.1 = k u.1 := by
    intro u v huv w000881
    by_contra w713276
    have w191821 : k u.1 < k v.1 := by
      have := (w371607 u v).1 ((hlt u v).2 (by rw [Fin.lt_def]; omega))
      omega
    have w181343 : (univ.filter fun z => key z < key v) =
        (univ.filter fun j => k j < k v.1 : Finset J) ×ˢ (univ : Finset Bool) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      constructor
      · intro hz
        have hzu : (q z : ℕ) ≤ q u := by have := (hlt z v).1 hz; rw [Fin.lt_def] at this; omega
        rcases hzu.lt_or_eq with h | h
        · have := (w371607 z u).1 ((hlt z u).2 (Fin.lt_def.2 h)); omega
        · rw [q.injective (Fin.ext h)]; exact w191821
      · intro hz; exact (w371607 z v).2 (Or.inl hz)
    have hpos : (q v : ℕ) = 2 * #{j | k j < k v.1} := by
      rw [← hP v]; unfold v585129; rw [w181343, card_product, card_univ, Fintype.card_bool, mul_comm]
    omega
  have w293437 : ∀ x, k (σ x).1 = k x.1 := by
    intro x
    have h := hσ x
    split_ifs at h with hx
    · exact hnb x (σ x) h hx
    · exact (hnb (σ x) x (by omega) (by omega)).symm
  have hlast : ∀ i, (σ (i, false)).2 = true → ∀ j, k j = k i → (q (j, false) : ℕ) ≤ q (i, false) := by
    intro i hi j hj
    obtain ⟨v, w573381⟩ : ∃ v, v = σ (i, false) := ⟨_, rfl⟩
    rw [← w573381] at hi
    have hkv : k v.1 = k i := by rw [w573381]; exact w293437 _
    have hvt : v = (v.1, true) := Prod.ext rfl hi
    have hbv : ∀ j, e (j, false) < e v := fun j => by rw [hvt]; exact hb j v.1
    have w974735 : (q v : ℕ) = (q (i, false) : ℕ) + 1 := by
      have h := hσ (i, false)
      rw [← w573381] at h
      split_ifs at h with hx
      · exact h
      · exfalso
        have h' := (w371607 v (i, false)).1 ((hlt _ _).2 (by rw [Fin.lt_def]; omega))
        have := hbv i
        dsimp only at h'
        omega
    by_contra hgt
    rcases (show (q v : ℕ) ≤ q (j, false) by omega).lt_or_eq with h | h
    · have h' := (w371607 v (j, false)).1 ((hlt _ _).2 (Fin.lt_def.2 h))
      have := hbv j
      dsimp only at h'
      omega
    · have := q.injective (Fin.ext h); rw [hvt] at this; simp at this
  refine ⟨σ, fun x y => ?_, w293437, fun i j hij hi hj => ?_⟩
  · rw [hP, hP]
    constructor
    · intro hxy
      apply q.injective; apply Fin.ext; rw [hσ]; split_ifs <;> omega
    · rintro rfl; rw [hσ]; split_ifs <;> omega
  · have := q.injective (Fin.ext (le_antisymm (hlast i hi j hij.symm) (hlast j hj i hij)))
    simpa using this.symm

end
end w357961.v810778.v335278
